import json,subprocess,time,datetime,re
from pathlib import Path
base=Path(__file__).resolve().parent
work=base/'empty_cwd'
cmd=['codex','exec','-m','gpt-6.3-astra','-c','model_reasoning_effort="low"','--ephemeral','--ignore-user-config','--ignore-rules','--skip-git-repo-check','--json','-s','read-only','-C',str(work),'-']
tags=['STRATEGY','NEW_FACT','LEMMA_NAME','LEMMA_PROOF','PROOF']
prompt='Do not use any tools, shell, commands, files, network, MCP or Lean. This is a formatting smoke test only. Reply directly in plain text with exactly the following five lines and nothing else:\n'+'\n'.join('<%s>%s</%s>'%(t,x,t) for t,x in zip(tags,['direct','NONE','NONE','NONE','trivial']))
def clean(s):
    return re.sub(r'(?i)(bearer\s+|sk-|eyJ[a-z0-9_-]+\.|(?:api[_-]?key|token|authorization)[= :]+)\S+',r'\1[redacted]',s)[:2000]
def smoke():
    assert not list(work.iterdir())
    out=base/'audit/smoke.json'
    assert not out.exists()
    stamp=datetime.datetime.now(datetime.timezone.utc).isoformat()
    start=time.monotonic_ns()
    try:
        p=subprocess.run(cmd,input=prompt.encode(),stdout=subprocess.PIPE,stderr=subprocess.PIPE,cwd=work)
        code=p.returncode; stdout=p.stdout;stderr=p.stderr
    except OSError as err:
        code=None;stdout=b'';stderr=str(err).encode()
    dur=time.monotonic_ns()-start
    events=[];tools=[];errors=[];answers=[];usage={};unknown=[]
    for line in stdout.splitlines():
        try:e=json.loads(line)
        except ValueError:unknown.append('unparsed');continue
        t=e.get('type');item=e.get('item',{});i=item.get('type')
        events.append([t,i])
        if i in ('command_execution','mcp_tool_call','file_change','web_search','collab_tool_call','tool_call','custom_tool_call'):
            key=[i,item.get('id')]
            if key not in tools:tools.append(key)
        elif i and i not in ('agent_message','reasoning'):unknown.append(i)
        if t=='item.completed' and i=='agent_message':answers.append(item['text'])
        elif t=='turn.completed':usage=e.get('usage') or {}
        elif t in ('error','turn.failed'):errors.append(clean(e.get('message') or e.get('error',{}).get('message','')))
        elif t not in ['thread.started','turn.started','item.started','item.completed','item.updated']:unknown.append(t)
    keys=['input_tokens','cached_input_tokens','output_tokens','reasoning_output_tokens']
    usage={k:usage.get(k) for k in keys}
    match=answers==[prompt.split('else:\n')[-1]]
    ok=code==0 and match and not tools and not unknown and not errors and None not in usage.values() and not list(work.iterdir())
    report=dict(started_at=stamp,elapsed_ns=dur,argv=cmd,prompt=prompt,exit_code=code,stderr=clean(stderr.decode(errors='replace')),events=events,errors=errors,tool_events=tools,unknown=unknown,usage=usage,exact_format=match,passed=ok)
    with out.open('x') as f:json.dump(report,f,ensure_ascii=False,indent=2)
    print({k:v for k,v in report.items() if k not in ['argv','prompt']})
    if not ok:raise SystemExit(1)
if __name__=='__main__':smoke()
