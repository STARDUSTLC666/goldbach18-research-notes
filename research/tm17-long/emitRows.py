from metric import duration
from route import emit
import contextlib,io
with contextlib.redirect_stdout(io.StringIO()):
    rows=emit()
verified=[(t,p,q,z)for t,p,q,k,z in rows if k==0 and duration(p)[1]==0 and duration(q)[1]==0]
assert [p+q for t,p,q,z in verified]==list(range(4,97,2))
print("""import LongClause
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace TM17.Long.Checked
def Processed (s : ℕ) : Prop := ∃ p q z t,
  p+q=s ∧ Rows.First p q ∧ t<13116124 ∧
  run table (blank 0) t=some (view (report p q 0 z))

theorem rowCheck (p q z a b t : ℕ)
    (pa : Nat.Prime p) (pb : Nat.Prime q)
    (pre : ∀ j < q, Nat.Prime j → ¬Nat.Prime (p+q-j))
    (boot : Go table a start (entry p q 0 z))
    (time : exitTime p q=b) (e : a+b=t) (lt : t<13116124) :
    Processed (p+q) := by
  refine ⟨p,q,z,t,rfl,⟨pa,pb,?_⟩,lt,?_⟩
  · intro i j u v sum
    by_contra! small
    exact pre j small v (by rwa [show p+q-j=i by omega])
  have g := iterate_sound (appendStep boot (primeMove p q 0 z b pa pb time) t e)
  rwa [startView] at g
""")
for a,p,q,z in verified:
    b=duration(p)[0]+q+3+duration(q)[0]
    name='bootPart' if a==69 else 'path'+str(a)
    rw=f't{p},t{q}' if p!=q else f't{p}'
    print(f'theorem sum{p+q} : Processed {p+q} :=')
    print(f'  rowCheck {p} {q} {z} {a} {b} {a+b} (by decide) (by decide) (by decide +kernel)')
    print(f'    {name} (by unfold exitTime; rw [{rw}]) rfl (by decide)')
print("""
theorem through96 {s : ℕ} (lo : 4≤s) (hi : s≤96) (ev : s%2=0) : Processed s := by""")
print('  have e : '+' ∨ '.join(f's={s}' for s in range(4,97,2))+' := by omega')
print('  rcases e with '+'|'.join('rfl' for _ in verified))
for s in range(4,97,2):print(f'  · exact sum{s}')
print("""
end TM17.Long.Checked
#print axioms TM17.Long.Checked.through96""")
