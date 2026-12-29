"""Offline transport addendum unit checks. Does not dispatch or change a paid record."""
from recover import *
from unittest.mock import patch
import counterbook
def test():
    assert __debug__ and not desk.locked()
    b=lines(BILLS);e=lines(LEDGER);xs=lines(FAIL)
    assert b[-1]['label'].startswith('F1335.prefix.r1.s1234.try0.post.manual')
    assert e[-1]['success']==1 and e[-1]['after']==b[-1]
    assert missing_count()==3
    summary=counterbook.tally()
    assert summary['failed']==3 and summary['client_only']==3 and summary['valid']==445
    assert len(list(STEP.glob('*/*/*.json')))==445
    assert not check_local({'http':0,'failure':'ValueError'})
    g=VerifiedGuard('prefix');g.failed=len(xs);g.nc=445;g.b0=b[0];g.peak=max(Z(x['used'])for x in b)
    g.tot=[sum(v)for v in zip(*(token_sum(read(p))for p in STEP.glob('*/*/*.json')))]
    target=[1,2,3]
    with patch.object(desk,'config',side_effect=AssertionError('network forbidden')) as spy,patch.object(desk,'cost',return_value=b[-1]),patch.object(time,'sleep'):
        assert g.check('offline')==b[-1]and g.failed==6
        assert [i for i in range(1,5)if not stampfile('F1335','prefix',1,i).is_file()]==target
        for k in ['success_calls','failed_calls','input_tokens']:
            with patch.object(desk,'cost',return_value=dict(b[-1],**{k:b[-1][k]+1})):
                try:g.check('offline')
                except (RuntimeError,ValueError):pass
                else:raise AssertionError(k)
                assert g.failed==6
        with patch.object(desk,'locked',return_value=True):
            try:resume()
            except RuntimeError as ex:assert 'Stage 2 closed'in str(ex)
            else:raise AssertionError('closure')
        spy.assert_not_called()
    assert not (D/'transport_patch.json').exists()
    note=dict(utc=utctime(),source=fhash(ROOT/'src/recover.py'),test=fhash(__file__),plan=sha(pinned()),ledger_before=fhash(LEDGER),
        local_count=missing_count(),preserved_successes=445,expected_retry=target,
        note='Only provider-unreported transport failures can be classified after seven readings over at least 115 s, stable token and call totals. No change to outcomes, message content, or order.')
    put(D/'transport_patch.json',note,locked=True)
    print('Original pins unmodified. Account success and token tests passed. Only unreceived seats eligible.')
if __name__=='__main__':test()
