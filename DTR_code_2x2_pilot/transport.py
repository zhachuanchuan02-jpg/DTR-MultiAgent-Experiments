"""One stateless Codex turn. No tools or project context."""
import json,os,subprocess as sp,tempfile,time

MODEL='gpt-6.3-astra'
COMMAND=['/opt/homebrew/bin/codex','exec','--ignore-user-config','--ignore-rules',
         '-c','skills.bundled.enabled=false','-c','features.shell_snapshot=false',
         '-c','features.memories=false','-m',MODEL,'-c','model_reasoning_effort=low',
         '-c','approval_policy=never','--sandbox','read-only','--skip-git-repo-check',
         '--json','-c','project_doc_max_bytes=0','-c','web_search="disabled"',
         '-c','features.shell_tool=false','-c','features.multi_agent=false','-']

def turn(messages,left,deadline):
    request=json.dumps(dict(transcript=messages,remaining_output_tokens=left,
        instruction='Return only the next JSON action within the remaining budget.'),ensure_ascii=False)
    env={k:v for k,v in os.environ.items() if k not in
         ('OPENAI_API_KEY','DTR_MODEL','CODEX_HOME','CODEX_API_KEY')}
    with tempfile.TemporaryDirectory() as cwd:
        try:
            proc=sp.run(COMMAND,cwd=cwd,env=env,input=request,text=True,capture_output=True,
                        check=True,timeout=deadline-time.monotonic())
        except sp.TimeoutExpired:raise TimeoutError
    replies=[]
    usage=[]
    for line in proc.stdout.splitlines():
        event=json.loads(line)
        kind=event['type']
        if kind in ('turn.failed','error'):raise RuntimeError('Codex turn failed')
        if kind=='item.completed':
            item=event['item']
            if item['type']=='agent_message':replies.append(item['text'])
            elif item['type']!='reasoning':raise RuntimeError('unexpected Codex tool')
        if kind=='turn.completed':usage.append(event['usage']['output_tokens'])
    if len(usage)!=1 or type(usage[0])!=int or usage[0]<=0:
        raise RuntimeError('missing or invalid Codex usage')
    n=usage[0]
    if n>left:return {},n
    if len(replies)!=1:return {},n
    try:action=json.loads(replies[0])
    except ValueError:return {},n
    return action if isinstance(action,dict) else {},n
