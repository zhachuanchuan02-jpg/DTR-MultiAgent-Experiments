from overview import *
# Additional exclusions made before locking the cohorts. No observed model outcomes.
GROUPS={
 'solvable_by_decide':'M238 F3123 F4847 F3836 F0407 F3600 F3313 F1835 F4077',
 'solvable_by_kernel_decide':'M072 M129',
 'niche_named_result':'F3361',
 'near_v2':'F1673 F4541 F3812 F3274 F4700 F2519 F2900 F4478 F2714 F0989 F2855 F3557 F0192',
 'near_pool':'F3482 F4929 F2329 F4831 F3804 F1793 F3067 F3443 F0524 F0161 F4028 F2112 F4676 F5101 F1630 F1785 F2499 F0484 F4772 F5414 F5439 F2701 F2517 F0238 F2847',
 'decide_inconclusive':'F4005 F3341 F3823 F1840',
 'simplified_or_degenerate':'F1069 F4165 F4559 F1640 F0525 F1641 F2600 F2802 F3558 F4378 F5243 F1506 F1606 F0348 F0557 F2659 F2612 F1660 F2806 F2788 F4339',
}
def rejects():
 return {j:k for k,js in GROUPS.items() for j in js.split()}
def eligible():
 bad=rejects();return {j:q for j,q in proved().items() if q['n']>=3 and q['n']<=45 and j not in bad}
if __name__=='__main__':
 a=eligible()
 for d in DOMAINS:
  qs=[q for q in a.values() if q['domain']==d]
  print(d,len(qs),'of 104',len(qs)-104,'3 / 4-15 / 16-20 / 21-30 / 31-45',*[sum(l<=q['n']<=h for q in qs) for l,h in [(3,3),(4,15),(16,20),(21,30),(31,45)]])
  print(' '.join(q['id'] for q in qs if q['id'][0]=='M'))
 print(len(a))
