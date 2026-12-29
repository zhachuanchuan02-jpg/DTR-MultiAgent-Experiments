"""Stateless transports. No server payloads or process diagnostics in exceptions."""
import http.client
import json
import math
import os
from pathlib import Path
import subprocess
import tempfile
import time
from urllib.parse import urlsplit

from bm25 import tokenize
from dr_common import ROOT

DS_MODEL = 'deepseek/deepseek-v4.1-flash-1214'
CODEX = '/opt/homebrew/bin/codex'
RETRY = {408, 429, 500, 502, 503, 504}


class TransportError(RuntimeError):
    pass


def _secrets(key=None):
    values = (key, os.environ.get('DS_API_KEY'), os.environ.get('OPENAI_API_KEY'),
              os.environ.get('CODEX_API_KEY'))
    return {value for value in values if value}


def _check_text(text, secrets):
    if any(secret in text for secret in secrets):
        raise TransportError('响应触发敏感信息拦截')


def _check_response(value, secrets):
    # Inspect all fields, including discarded reasoning and nested JSON actions.
    pending = [value]
    while pending and secrets:
        item = pending.pop()
        if isinstance(item, dict):
            pending.extend(item.keys())
            pending.extend(item.values())
        elif isinstance(item, list):
            pending.extend(item)
        elif isinstance(item, str):
            _check_text(item, secrets)
            if '\\' in item and item.lstrip().startswith(('{', '[', '"')):
                try:
                    pending.append(json.loads(item))
                except ValueError:
                    pass


def _checked_receipt(text, usage, prompt, started, secrets):
    record = receipt(text, usage, prompt, started, require_usage=True)
    _check_response(record, secrets)
    return record


def estimate(text):
    return math.ceil(len(text) / 3.5)


def receipt(text, usage, prompt, started, require_usage=False):
    if not isinstance(text, str) or not isinstance(usage, dict):
        raise TransportError('后端未返回可识别的结果')
    try:
        text.encode()
    except UnicodeError:
        raise TransportError('后端文本编码错误') from None
    details = usage.get('completion_tokens_details') or usage.get('output_tokens_details') or {}
    if not isinstance(details, dict):
        raise TransportError('用量记录错误')
    reasoning = usage.get('reasoning_tokens', usage.get(
        'reasoning_output_tokens', details.get('reasoning_tokens')))
    prompt_n = usage.get('prompt_tokens', usage.get('input_tokens'))
    output_n = usage.get('completion_tokens', usage.get('output_tokens'))
    if require_usage and not all(type(n) is int and n > 0 for n in (prompt_n, output_n)):
        raise TransportError('缺少有效的输入或输出用量，已停机')
    if reasoning is None:
        if require_usage:
            raise TransportError('缺少推理用量，已停机')
        reasoning = 0
    if prompt_n is None or prompt_n == 0:
        prompt_n = estimate(prompt)
    if output_n is None or output_n == 0:
        output_n = estimate(text)
    if any(type(n) is not int or n < 0 for n in (reasoning, prompt_n, output_n)):
        raise TransportError('用量记录错误')
    return dict(text=text, usage=dict(prompt_tokens=prompt_n, completion_tokens=output_n,
                                      reasoning_tokens=reasoning), seconds=time.monotonic() - started)


def weekly_percent(sessions=None):
    root = sessions or Path.home() / '.codex/sessions'
    try:
        files = sorted(root.rglob('*.jsonl'), key=lambda p: p.stat().st_mtime_ns,
                       reverse=True)
        for path in files[:24]:
            with path.open('rb') as f:
                f.seek(max(0, path.stat().st_size - 2097152))
                lines = f.read().splitlines()
            for line in reversed(lines):
                if b'"rate_limits"' not in line:
                    continue
                try:
                    event = json.loads(line)
                except (ValueError, UnicodeError):
                    continue
                payload = event.get('payload') or event
                rate = payload.get('rate_limits') or {}
                for slot in ('secondary', 'primary'):
                    window = rate.get(slot) or {}
                    if window.get('window_minutes') == 10080:
                        used = window.get('used_percent')
                        if type(used) not in (float, int) or not 0 <= used <= 100:
                            raise TransportError('七天额度记录异常，已停机')
                        if used >= 85:
                            raise TransportError('七天额度已用至少百分之八十五，已停机')
                        return used
    except (OSError, AttributeError, TypeError):
        raise TransportError('七天额度读取失败，已停机') from None
    raise TransportError('最近会话缺少七天额度记录，已停机')


def parse_codex(stream, prompt, started, returncode=0):
    secrets = _secrets()
    _check_text(stream, secrets)
    last, usage = None, {}
    completed = failed = False
    for line in stream.splitlines():
        try:
            event = json.loads(line)
        except ValueError:
            continue
        _check_response(event, secrets)
        if not isinstance(event, dict):
            continue
        kind = event.get('type')
        if kind == 'turn.failed':
            failed = True
        elif kind in ('turn.started', 'error'):
            # A reconnect must be followed by a fresh message and completion.
            last, usage, completed = None, {}, False
        item = event.get('item')
        if not isinstance(item, dict):
            item = {}
        if kind in ('item.completed', 'item.started') and item.get('type') in (
                'command_execution', 'mcp_tool_call', 'web_search', 'collab_tool_call'):
            raise TransportError('检测到额外工具调用，已停机')
        if kind == 'item.completed' and item.get('type') == 'agent_message':
            last = item.get('text')
        elif kind == 'agent_message':
            last = event.get('text')
        if kind in ('response.completed', 'turn.completed') and event.get('usage'):
            usage = event['usage']
        if kind == 'turn.completed':
            completed = True
    if returncode:
        raise TransportError('本地模型进程异常退出')
    if failed or not completed:
        raise TransportError('本地模型调用失败')
    if not isinstance(last, str) or not last.strip():
        raise TransportError('本地模型没有返回消息')
    return _checked_receipt(last, usage, prompt, started, secrets)


def gpt(prompt, remaining, timeout):
    started = time.monotonic()
    weekly_percent()
    cmd = [CODEX, 'exec', '--disable', 'plugins', '--skip-git-repo-check',
           '-m', 'gpt-6.3-astra', '-c', 'model_reasoning_effort="low"',
           '-c', 'features.shell_tool=false', '-c', 'features.multi_agent=false',
           '-c', 'web_search="disabled"', '-c', 'mcp_servers={}',
           '--sandbox', 'read-only', '--json', '-']
    env = os.environ.copy()
    for name in ('OPENAI_API_KEY', 'CODEX_API_KEY', 'DTR_MODEL', 'DS_API_KEY',
                 'DS_API_BASE', 'PWD', 'OLDPWD'):
        env.pop(name, None)
    try:
        with tempfile.TemporaryDirectory(dir=ROOT, prefix='.empty-') as cwd:
            proc = subprocess.run(cmd, cwd=cwd, input=prompt, encoding='utf-8',
                                  stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                                  env=env, timeout=max(.001, timeout - (time.monotonic() - started)))
    except subprocess.TimeoutExpired:
        raise TimeoutError from None
    except (OSError, UnicodeError):
        raise TransportError('无法启动本地模型') from None
    return parse_codex(proc.stdout, prompt, started, proc.returncode)


def ds_settings():
    key = os.environ.get('DS_API_KEY')
    if not key:
        raise TransportError('缺少访问凭据，请通过 api.sh 启动')
    if os.environ.get('DS_MODEL', DS_MODEL) != DS_MODEL:
        raise TransportError('模型配置与冻结设置不符')
    try:
        base = urlsplit(os.environ.get('DS_API_BASE', ''))
        if (base.scheme != 'https' or not base.hostname or base.username is not None
                or base.query or base.fragment or not (base.port or 443)):
            raise ValueError
    except ValueError:
        raise TransportError('请通过 api.sh 配置有效的加密服务地址') from None
    return base, key


def ds(prompt, remaining, timeout):
    started = time.monotonic()
    base, key = ds_settings()
    secrets = _secrets(key)
    body = json.dumps(dict(model=DS_MODEL, messages=[dict(role='user', content=prompt)],
                           thinking={'type': 'disabled'}, temperature=0.2,
                           max_tokens=min(remaining, 1024))).encode()
    path = base.path.rstrip('/') + '/chat/completions'
    for attempt in range(3):
        left = timeout - (time.monotonic() - started)
        if left <= 0:
            raise TimeoutError
        conn = None
        try:
            conn = http.client.HTTPSConnection(base.hostname, base.port, timeout=left)
            conn.request('POST', path, body, {'Authorization': 'Bearer ' + key,
                                             'Content-Type': 'application/json'})
            response = conn.getresponse()
            raw = response.read()
            _check_text(raw.decode('utf-8', errors='replace') if isinstance(raw, bytes) else raw,
                        secrets)
            try:
                obj = json.loads(raw)
            except ValueError:
                if response.status == 200:
                    raise
                obj = None
            _check_response(obj, secrets)
            if response.status == 200:
                text = obj['choices'][0]['message']['content']
                return _checked_receipt(text, obj.get('usage') or {}, prompt, started, secrets)
            if response.status not in RETRY:
                raise TransportError('请求被服务拒绝')
        except (OSError, http.client.HTTPException):
            pass
        except (ValueError, KeyError, IndexError, TypeError, AttributeError):
            raise TransportError('无法解析服务返回结果') from None
        finally:
            if conn is not None:
                conn.close()
        if attempt < 2:
            time.sleep(max(0, min(2 ** attempt, timeout - (time.monotonic() - started))))
    raise TransportError('请求重试后仍然失败')


def mock(prompt, remaining, timeout):
    """Exercise the same JSON protocol using only the visible stage transcript."""
    started = time.monotonic()
    data = json.loads(prompt)
    question = data['question']
    turns = data['current']
    n = len(turns)
    if 'previous' in data:
        previous = data['previous']['current']
        if n == 0:
            used = set(tokenize(question))
            for t in previous:
                used.update(tokenize(json.loads(t['text']).get('query', '')))
            term = next(w for t in previous
                        for w in tokenize(t['result'].get('text', '')) if w not in used)
            obj = dict(action='search', query=term)
        elif n == 1:
            obj = dict(action='read_doc', doc_id=turns[0]['result']['hits'][0]['doc_id'])
        else:
            obj = dict(action='submit', answer='offline check', direction='relation')
    elif n == 0:
        obj = dict(action='search', query=question)
    elif n in (1, 3):
        ids = [t['result'].get('doc_id') for t in turns]
        hits = turns[-1]['result']['hits']
        obj = dict(action='read_doc', doc_id=next(h['doc_id'] for h in hits
                                                  if h['doc_id'] not in ids))
    elif n in (2, 4):
        used = set(tokenize(question))
        for t in turns:
            used.update(tokenize(json.loads(t['text']).get('query', '')))
        term = next(w for t in reversed(turns)
                    for w in tokenize(t['result'].get('text', '')) if w not in used)
        obj = dict(action='search', query=term)
    else:
        obj = dict(action='submit', answer='offline check', direction='relation')
    return receipt(json.dumps(obj), {}, prompt, started)


BACKENDS = dict(gpt=gpt, ds=ds, mock=mock)
