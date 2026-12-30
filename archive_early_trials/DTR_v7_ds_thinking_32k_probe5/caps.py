from transport import *
with exclusive():
    for n in (32768,65536):
        PARAM.update(max_tokens=n)
        p=ROOT/'limits'/f'{n}.reply'
        pin(p.with_suffix('.params'),PARAM)
        try:x=call(p,'Reply with OK only.')
        except RuntimeError:
            status=read(p.with_suffix('.try0'))['status']
            print(n,status)
            if n==65536 and status in (400,422):break
            raise
        print(n,x['http'],x['usage'])
        put(ROOT/'selected.json',PARAM)
