from transport import *
print('7d',quota_guard(),flush=True)
p=Path('/tmp/astra_v6_probe.reply')
assert not p.exists()
x=call(p,'Reply with exactly OK')
assert x['content'].strip()=='OK'
print('OK',x['usage'],x['attempt'])
