import io,unittest,subprocess
from unittest.mock import patch, Mock
import run_t7_tip_only_astra as t
from run_t7_tip_only_astra import p,T,out,read,canonical,Counter
qs=t.cohort()
class Tests(unittest.TestCase):
    def test_r3_bytes(self):
        for q,s in qs:
            base=out/q['id']
            r2=p.history(base,s)
            for i in p.SEATS:
                data=p.request_data(q,T,3,i,[],s,r2)[0]
                for a in (p.KEEP,p.FACT_ONLY):
                    self.assertEqual((canonical(data)+'\n').encode(),(base/a/f'r3s{i}.input').read_bytes())
    def test_routing(self):
        for q,s in qs[:10]:
            for r in (4,5):
                prev=read(out/q['id']/p.KEEP/f'r{r-1}.json')['body']['items']
                card=prev[0][2]
                card['facts']={'L31':{'goal':'MARKER'}}
                for tip in ('Try induction','','  \n'):
                    card['tip']=tip
                    for i in p.SEATS:
                        data,vis,pub,me,prior=p.request_data(q,T,r,i,prev,s,[])
                        peers=t.state(T,r,i,prev,s,[])[1]
                        expected=[c for _,_,c in prev if c['seat'] not in (1,i)]
                        if i!=1 and tip.strip():expected.insert(0,dict(card,facts={}))
                        self.assertEqual(peers,expected)
                        self.assertEqual(data['peers'],[c['seat'] for c in expected])
                        if i!=1:
                            self.assertNotIn('L31',pub|set(vis))
                            self.assertNotIn('MARKER',data['prompt'])
    def test_pause(self):
        with patch.object(t,'latest',return_value=96):
            self.assertRaises(t.Pause,t.Guard(96).reserve)
        for msg in ('usage_limit','quota_exceeded','429 usage_limit_reached','quota exceeded'):
            with self.subTest(msg=msg),self.assertRaisesRegex(t.Pause,'^quota exceeded$'):
                t.checked(subprocess.CompletedProcess([],1,'',msg))
    def test_transient(self):
        for msg in ('429','rate limit','too many requests','rate_limit_exceeded','429 timed out'):
            with self.subTest(msg=msg),self.assertRaises(TimeoutError):
                t.checked(subprocess.CompletedProcess([],1,'',msg))
        with self.assertRaises(TimeoutError):
            t.checked(subprocess.CompletedProcess([],0,'{"type":"turn.failed","message":"Too many requests"}',''))
    def test_quota_age(self):
        base,f=Mock(),Mock()
        base.glob.return_value=[f]
        data=(b'{"timestamp":"2026-01-01T00:00:00Z","payload":{"type":"token_count","rate_limits":{"primary":{"used_percent":69}}}}')
        f.open.return_value=io.BytesIO(data)
        with patch.object(t.time,'time',return_value=1767225600+1800):
            self.assertEqual(t.latest(base),69)
        f.open.return_value=io.BytesIO(data)
        with patch.object(t.time,'time',return_value=1767225600+1801):
            self.assertRaises(t.Pause,t.latest,base)
    def test_resume(self):
        q,s=qs[0]
        with patch.object(p,'call',side_effect=AssertionError),patch.object(p,'pin',side_effect=AssertionError):
            p.run(q,p.KEEP,s)
    def test_report(self):
        self.assertEqual(t.flip([1,2,1,0]),.25)
        rows=[(q['domain'],{a:t.metrics(q,s,a) for a in p.ARMS}) for q,s in qs]
        for _,x in rows:x[T]=x[p.OFF].copy()
        self.assertEqual([sum(x[a]['win'] for _,x in rows) for a in p.ARMS],[25,28,32,27])
        self.assertIn('FACT × TIP',t.render(rows))
        rows[0][1][T]['full 1>N']=1
        self.assertRaises(ValueError,t.render,rows)
if __name__=='__main__':unittest.main(verbosity=2)
