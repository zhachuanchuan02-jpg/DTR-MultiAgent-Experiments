from unittest.mock import patch
from run_high_probe10 import T6, T8, cohort, p, request, t6, transport, v

assert 'model_reasoning_effort=high' in transport.CMD
assert 'model_reasoning_effort=low' not in transport.CMD
assert transport.PARAM['reasoning_effort'] == 'high'
assert v.ENV == p.ROOT/'lean_env'
with patch('subprocess.run', side_effect=RuntimeError('offline')) as mock:
    try:
        transport.invoke('offline')
    except RuntimeError as exc:
        assert str(exc) == 'offline'
    assert mock.call_args.kwargs['timeout'] == 600

entries = cohort()
assert [q['id'] for q, _, _ in entries] == p.read(p.ROOT/'pilot30_cohort.json')['pids'][:10]
for q, snap, r2 in entries:
    prev = [({**e, 'candidate': None}, private, card) for e, private, card in r2]
    for r in range(3, 6):
        for i in t6.SEATS:
            args = q, r, i, prev if r > 3 else [], snap, r2
            a = request(T6, *args)[0]['prompt']
            b = request(T8, *args)[0]['prompt']
            assert 'Exception to No sorry' not in a
            assert ('Exception to No sorry' in b) == (r < 5)
            assert 'No sorry' in b and (r < 5 or a == b)
print('PASS: high, 600s, 10 prefixes, 120 paired prompts (offline)')
