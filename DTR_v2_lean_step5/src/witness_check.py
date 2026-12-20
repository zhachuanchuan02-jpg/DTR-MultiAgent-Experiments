"""Auxiliary mathematical sanity check on the three stalled calibration problems.
These locally authored proofs are NEVER solver output, a seed, a board or a hint.
There is no import from this script into generation, analysis of solve rates,
or the audit of Step-5 responses. No holdout theorem has a witness here.
"""
from common import *
from subprocess import run,PIPE,STDOUT
BODIES={
'F3647':'''  have affine (x : ℝ) : f x = (f 1 - 1) * x + 1 := by
    have u := h (x+1) 1
    rw [add_assoc] at u
    linear_combination f 1 * h x 1 - f x * h 1 1 + u - h x (1+1)
  have z : f 1 * (f 1 - 2) = 0 := by
    linear_combination h 1 1 + affine (1+1)
  rcases mul_eq_zero.mp z with hz | hz
  · left
    intro t
    rw [affine t, hz]
    ring
  · right
    intro t
    rw [affine t, sub_eq_zero.mp hz]
    ring''',
'F3746':'''  obtain ⟨m, hm⟩ := h₀
  obtain ⟨n, hn⟩ := h₁
  have div : (11 : ℤ) ∣ m^2 + n^2 := ⟨x + y, by linarith⟩
  have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd (m^2 + n^2) 11).mpr div
  push_cast at zero
  have finite_check : ∀ a b : ZMod 11, a^2 + b^2 = 0 → a = 0 ∧ b = 0 := by decide
  obtain ⟨hm0, hn0⟩ := finite_check _ _ zero
  obtain ⟨s, hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd m 11).mp hm0
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd n 11).mp hn0
  norm_num at hs ht
  rw [hs] at hm
  rw [ht] at hn
  constructor
  · refine ⟨6 * t^2 - 5 * s^2, ?_⟩
    linarith
  · refine ⟨6 * s^2 - 5 * t^2, ?_⟩
    linarith''',
'F2423':'''  constructor
  · intro rel
    have inj : Function.Injective f := by
      intro x y he
      have u := rel x 0
      rw [he, rel y 0] at u
      omega
    let a := f 1 - f 0
    have step (x : ℤ) : f (x + 1) = f x + a := by
      have e : -f x - f 1 = -f (x + 1) - f 0 := by
        apply inj
        rw [rel, rel]
        omega
      dsimp [a]
      omega
    have affine (x : ℤ) : f x = a * x + f 0 := by
      induction x using Int.induction_on with
      | zero => ring
      | succ n ih => rw [step, ih]; ring
      | pred n ih =>
        have e := step (-(n : ℤ) - 1)
        rw [sub_add_cancel, ih] at e
        linear_combination -e
    have t0 := rel 0 0
    have t1 := rel 1 0
    rw [affine (-f 0 - f 0)] at t0
    rw [affine (-f 1 - f 0), affine 1] at t1
    have z : (a - 1) * (a + 1) = 0 := by linear_combination t0 - t1
    rcases mul_eq_zero.mp z with hz | hz
    · have ha : a = 1 := by omega
      rw [ha] at t0
      intro x
      rw [affine x, ha]
      omega
    · have ha : a = -1 := by omega
      rw [ha] at t0
      omega
  · intro h x y
    rw [h, h, h]
    ring'''
}
def check():
    subset=read(ROOT/'data/inspection.json')
    require(set(subset)==set(BODIES),'not the three fixed pilot problems')
    qs={q['id']:q for q in read(ROOT/'data/calibration.json') if q['id'] in subset}
    material=['import Mathlib','set_option autoImplicit false','set_option Elab.async false','set_option maxHeartbeats 450000','set_option maxRecDepth 2000','open scoped Real Nat Topology Polynomial BigOperators','-- External sanity witnesses. Excluded from all solver metrics.']
    for i,body in BODIES.items():
        q=qs[i];statement='theorem DtrGoal '+q['binders']+' : '+q['goal']+' := by'
        require(sha(statement)==q['decl_sha'],'decl mismatch')
        material+=['namespace Witness'+i,statement,body,'example '+q['binders']+' : ('+q['goal']+') := @DtrGoal '+' '.join(q['args']),'#print axioms DtrGoal','end Witness'+i]
    data='\n'.join(material)+'\n'
    require(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|trustCompiler)\b',data),'prohibited')
    env=ROOT/'lean_env';p=env/'Gate1SanityOnly.lean';p.write_text(data)
    start=utctime()
    r=run([str(env/'runlean'),p.name],cwd=env,env={'HOME':str(Path.home()),'PATH':'/usr/bin:/bin','LANG':'en_US.UTF-8'},stdout=PIPE,stderr=STDOUT,timeout=1000)
    out=r.stdout.decode();(ROOT/'logs/Gate1SanityOnly.log').write_text(out)
    matches={k:sorted(set(v.split(', '))-{''}) for k,v in re.findall(r"'Witness(\w+)\.DtrGoal' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",out)}
    ok=r.returncode==0 and 'sorry' not in out and set(matches)==set(qs) and all(set(a)<={'propext','Classical.choice','Quot.sound'} for a in matches.values())
    summary=dict(start=start,end=utctime(),ok=ok,exit=r.returncode,source_sha=sha(data),log_sha=sha(out),axioms=matches,
                 declarations={i:x['decl_sha'] for i,x in qs.items()},authorship='Codex, separate QA only',step5_generated=False,include_in_recovery=False,scope='local solvability only')
    put(ROOT/'analysis/sanity_only.json',summary)
    print(summary)
    require(ok,'local proof correction needed')
if __name__=='__main__':check()
