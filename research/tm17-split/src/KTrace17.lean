import KStart17
import Guard17
/-! A negative run certificate for the K-start, O0=1LL experiment. -/
set_option autoImplicit false
set_option maxRecDepth 70000
set_option maxHeartbeats 10000000
namespace TM17.Split
open TM17.Guard

/-- On O0, the blank between the two blocks for (7,5) is at relative position −8. -/
def away (x : Tape 17) : Bool :=
  x.s != 14 || x.here || x.left[7]?.getD false

theorem awaySafe (x : Tape 17) (ok : away x = true) : view x ≠ signal 7 5 := by
  intro eq
  have a : x.s = 14 := congrArg Prod.fst eq
  have b : x.here = false := congrArg (fun c : Config 17 => c.2 0) eq
  have d : x.left[7]?.getD false = false := by
    have u := congrArg (fun c : Config 17 => c.2 (.negSucc 7)) eq
    exact u.trans (by decide : (signal 7 5).2 (.negSucc 7) = false)
  simp [away,a,b,d] at ok

private theorem plain {n : ℕ} {x y : Tape 17} (h : Go (table none) n x y) :
    Cert (table hook) (signal 7 5) n x y := by
  have g := iterate_sound h
  exact ⟨(independence hook g le_rfl).trans g,
    fun _ lt e => avoids hook g lt e ⟨rfl,signalRead 7 5⟩⟩

private theorem slot {x y : Tape 17} (ok : away x = true) (h : Go (table hook) 1 x y) :
    Cert (table hook) (signal 7 5) 1 x y := by
  refine ⟨iterate_sound h,?_⟩
  intro t lt eq
  rw [show t=0 by omega] at eq
  exact awaySafe x ok (Option.some.inj eq)


def snap1663 : Tape 17 := R 11 (one 4 (zero 1 (one 8 (zero 10 [])))) (zero 1 (one 1 (zero 25 [])))
private theorem part1663 : Cert (table hook) (signal 7 5) 1 out7 snap1663 := by
  exact slot (by decide) rfl
def snap1787 : Tape 17 := R 14 (zero 1 (one 7 (zero 1 (one 8 (zero 10 []))))) (zero 23 [])
private theorem part1787 : Cert (table hook) (signal 7 5) 124 snap1663 snap1787 := by
  apply plain
  unfold Go
  decide +kernel
def snap1788 : Tape 17 := R 11 (one 7 (zero 1 (one 8 (zero 10 [])))) (zero 1 (one 1 (zero 22 [])))
private theorem part1788 : Cert (table hook) (signal 7 5) 1 snap1787 snap1788 := by
  exact slot (by decide) rfl
def snap1962 : Tape 17 := R 5 (zero 3 (one 1 (zero 1 (one 1 (zero 10 []))))) (zero 2 (one 11 (zero 21 [])))
private theorem part1962 : Cert (table hook) (signal 7 5) 174 snap1788 snap1962 := by
  apply plain
  unfold Go
  decide +kernel
def snap2262 : Tape 17 := R 6 (zero 5 (one 1 (zero 1 (one 2 (zero 1 (one 6 (zero 10 []))))))) (zero 2 (one 1 (zero 21 [])))
private theorem part2262 : Cert (table hook) (signal 7 5) 300 snap1962 snap2262 := by
  apply plain
  unfold Go
  decide +kernel
def snap2562 : Tape 17 := R 6 (one 1 (zero 5 (one 1 (zero 1 (one 6 (zero 10 [])))))) (zero 1 (one 3 (zero 22 [])))
private theorem part2562 : Cert (table hook) (signal 7 5) 300 snap2262 snap2562 := by
  apply plain
  unfold Go
  decide +kernel
def snap2862 : Tape 17 := R 7 (one 7 (zero 1 (one 6 (zero 10 [])))) (one 2 (zero 2 (one 1 (zero 21 []))))
private theorem part2862 : Cert (table hook) (signal 7 5) 300 snap2562 snap2862 := by
  apply plain
  unfold Go
  decide +kernel
def snap3162 : Tape 17 := R 11 (zero 2 (one 1 (zero 1 (one 6 (zero 10 []))))) (one 7 (zero 23 []))
private theorem part3162 : Cert (table hook) (signal 7 5) 300 snap2862 snap3162 := by
  apply plain
  unfold Go
  decide +kernel
def snap3200 : Tape 17 := R 14 (zero 1 (one 12 (zero 1 (one 6 (zero 10 []))))) (zero 20 [])
private theorem part3200 : Cert (table hook) (signal 7 5) 38 snap3162 snap3200 := by
  apply plain
  unfold Go
  decide +kernel
def snap3201 : Tape 17 := R 11 (one 12 (zero 1 (one 6 (zero 10 [])))) (zero 1 (one 1 (zero 19 [])))
private theorem part3201 : Cert (table hook) (signal 7 5) 1 snap3200 snap3201 := by
  exact slot (by decide) rfl
def snap3462 : Tape 17 := R 11 (zero 1 (one 12 (zero 1 (one 6 (zero 10 []))))) (zero 20 [])
private theorem part3462 : Cert (table hook) (signal 7 5) 261 snap3201 snap3462 := by
  apply plain
  unfold Go
  decide +kernel
def snap3741 : Tape 17 := R 14 (zero 1 (one 15 (zero 1 (one 6 (zero 10 []))))) (zero 17 [])
private theorem part3741 : Cert (table hook) (signal 7 5) 279 snap3462 snap3741 := by
  apply plain
  unfold Go
  decide +kernel
def snap3742 : Tape 17 := R 11 (one 15 (zero 1 (one 6 (zero 10 [])))) (zero 1 (one 1 (zero 16 [])))
private theorem part3742 : Cert (table hook) (signal 7 5) 1 snap3741 snap3742 := by
  exact slot (by decide) rfl
def snap3762 : Tape 17 := R 11 (one 13 (zero 1 (one 6 (zero 10 [])))) (one 2 (zero 1 (one 1 (zero 16 []))))
private theorem part3762 : Cert (table hook) (signal 7 5) 20 snap3742 snap3762 := by
  apply plain
  unfold Go
  decide +kernel
def snap4062 : Tape 17 := R 11 (zero 12 (one 1 (zero 1 (one 6 (zero 10 []))))) (one 2 (zero 1 (one 1 (zero 16 []))))
private theorem part4062 : Cert (table hook) (signal 7 5) 300 snap3762 snap4062 := by
  apply plain
  unfold Go
  decide +kernel
def snap4362 : Tape 17 := R 6 (zero 11 (one 4 (zero 1 (one 4 (zero 10 []))))) (zero 1 (one 3 (zero 16 [])))
private theorem part4362 : Cert (table hook) (signal 7 5) 300 snap4062 snap4362 := by
  apply plain
  unfold Go
  decide +kernel
def snap4662 : Tape 17 := R 6 (zero 1 (one 4 (zero 1 (one 4 (zero 10 []))))) (one 13 (zero 1 (one 1 (zero 15 []))))
private theorem part4662 : Cert (table hook) (signal 7 5) 300 snap4362 snap4662 := by
  apply plain
  unfold Go
  decide +kernel
def snap4962 : Tape 17 := R 0 (one 5 (zero 1 (one 4 (zero 10 [])))) (one 1 (zero 1 (one 7 (zero 1 (one 5 (zero 15 []))))))
private theorem part4962 : Cert (table hook) (signal 7 5) 300 snap4662 snap4962 := by
  apply plain
  unfold Go
  decide +kernel
def snap5262 : Tape 17 := R 5 (zero 2 (one 1 (zero 3 (one 5 (zero 1 (one 4 (zero 10 []))))))) (one 6 (zero 1 (one 2 (zero 15 []))))
private theorem part5262 : Cert (table hook) (signal 7 5) 300 snap4962 snap5262 := by
  apply plain
  unfold Go
  decide +kernel
def snap5562 : Tape 17 := R 12 (zero 3 (one 1 (zero 6 (one 3 (zero 1 (one 4 (zero 10 []))))))) (zero 1 (one 6 (zero 15 [])))
private theorem part5562 : Cert (table hook) (signal 7 5) 300 snap5262 snap5562 := by
  apply plain
  unfold Go
  decide +kernel
def snap5862 : Tape 17 := R 1 (zero 8 (one 1 (zero 9 (one 1 (zero 1 (one 4 (zero 10 []))))))) (one 1 (zero 15 []))
private theorem part5862 : Cert (table hook) (signal 7 5) 300 snap5562 snap5862 := by
  apply plain
  unfold Go
  decide +kernel
def snap6162 : Tape 17 := R 6 (zero 1 (one 1 (zero 10 (one 1 (zero 1 (one 4 (zero 10 []))))))) (zero 1 (one 3 (zero 1 (one 2 (zero 15 [])))))
private theorem part6162 : Cert (table hook) (signal 7 5) 300 snap5862 snap6162 := by
  apply plain
  unfold Go
  decide +kernel
def snap6462 : Tape 17 := R 11 (zero 6 (one 1 (zero 1 (one 4 (zero 10 []))))) (one 5 (zero 1 (one 3 (zero 1 (one 3 (zero 15 []))))))
private theorem part6462 : Cert (table hook) (signal 7 5) 300 snap6162 snap6462 := by
  apply plain
  unfold Go
  decide +kernel
def snap6762 : Tape 17 := R 11 (zero 11 (one 2 (zero 1 (one 4 (zero 10 []))))) (zero 1 (one 1 (zero 1 (one 4 (zero 15 [])))))
private theorem part6762 : Cert (table hook) (signal 7 5) 300 snap6462 snap6762 := by
  apply plain
  unfold Go
  decide +kernel
def snap7062 : Tape 17 := R 6 (one 1 (zero 10 (one 4 (zero 1 (one 4 (zero 10 [])))))) (zero 1 (one 3 (zero 16 [])))
private theorem part7062 : Cert (table hook) (signal 7 5) 300 snap6762 snap7062 := by
  apply plain
  unfold Go
  decide +kernel
def snap7362 : Tape 17 := R 7 (one 7 (zero 1 (one 4 (zero 10 [])))) (zero 1 (one 7 (zero 1 (one 3 (zero 16 [])))))
private theorem part7362 : Cert (table hook) (signal 7 5) 300 snap7062 snap7362 := by
  apply plain
  unfold Go
  decide +kernel
def snap7662 : Tape 17 := R 7 (zero 2 (one 11 (zero 1 (one 4 (zero 10 []))))) (zero 1 (one 2 (zero 2 (one 2 (zero 15 [])))))
private theorem part7662 : Cert (table hook) (signal 7 5) 300 snap7362 snap7662 := by
  apply plain
  unfold Go
  decide +kernel
def snap7962 : Tape 17 := R 7 (zero 12 (one 1 (zero 1 (one 4 (zero 10 []))))) (zero 1 (one 2 (zero 1 (one 2 (zero 16 [])))))
private theorem part7962 : Cert (table hook) (signal 7 5) 300 snap7662 snap7962 := by
  apply plain
  unfold Go
  decide +kernel
def snap8262 : Tape 17 := R 7 (zero 2 (one 5 (zero 1 (one 4 (zero 10 []))))) (zero 1 (one 9 (zero 1 (one 1 (zero 16 [])))))
private theorem part8262 : Cert (table hook) (signal 7 5) 300 snap7962 snap8262 := by
  apply plain
  unfold Go
  decide +kernel
def snap8562 : Tape 17 := R 8 (one 9 (zero 1 (one 4 (zero 10 [])))) (one 9 (zero 17 []))
private theorem part8562 : Cert (table hook) (signal 7 5) 300 snap8262 snap8562 := by
  apply plain
  unfold Go
  decide +kernel
def snap8862 : Tape 17 := R 11 (zero 2 (one 1 (zero 1 (one 4 (zero 10 []))))) (one 15 (zero 17 []))
private theorem part8862 : Cert (table hook) (signal 7 5) 300 snap8562 snap8862 := by
  apply plain
  unfold Go
  decide +kernel
def snap8924 : Tape 17 := R 14 (zero 1 (one 20 (zero 1 (one 4 (zero 10 []))))) (zero 14 [])
private theorem part8924 : Cert (table hook) (signal 7 5) 62 snap8862 snap8924 := by
  apply plain
  unfold Go
  decide +kernel
def snap8925 : Tape 17 := R 11 (one 20 (zero 1 (one 4 (zero 10 [])))) (zero 1 (one 1 (zero 13 [])))
private theorem part8925 : Cert (table hook) (signal 7 5) 1 snap8924 snap8925 := by
  exact slot (by decide) rfl
def snap9162 : Tape 17 := R 7 (one 9 (zero 1 (one 4 (zero 10 [])))) (zero 1 (one 10 (zero 1 (one 1 (zero 13 [])))))
private theorem part9162 : Cert (table hook) (signal 7 5) 237 snap8925 snap9162 := by
  apply plain
  unfold Go
  decide +kernel
def snap9462 : Tape 17 := R 6 (one 1 (zero 19 (one 1 (zero 1 (one 4 (zero 10 [])))))) (zero 14 [])
private theorem part9462 : Cert (table hook) (signal 7 5) 300 snap9162 snap9462 := by
  apply plain
  unfold Go
  decide +kernel
def snap9762 : Tape 17 := R 6 (zero 12 (one 9 (zero 1 (one 4 (zero 10 []))))) (one 1 (zero 13 []))
private theorem part9762 : Cert (table hook) (signal 7 5) 300 snap9462 snap9762 := by
  apply plain
  unfold Go
  decide +kernel
def snap10062 : Tape 17 := R 7 (one 1 (zero 1 (one 4 (zero 10 [])))) (one 20 (zero 14 []))
private theorem part10062 : Cert (table hook) (signal 7 5) 300 snap9762 snap10062 := by
  apply plain
  unfold Go
  decide +kernel
def snap10137 : Tape 17 := R 14 (zero 1 (one 23 (zero 1 (one 4 (zero 10 []))))) (zero 11 [])
private theorem part10137 : Cert (table hook) (signal 7 5) 75 snap10062 snap10137 := by
  apply plain
  unfold Go
  decide +kernel
def snap10138 : Tape 17 := R 11 (one 23 (zero 1 (one 4 (zero 10 [])))) (zero 1 (one 1 (zero 10 [])))
private theorem part10138 : Cert (table hook) (signal 7 5) 1 snap10137 snap10138 := by
  exact slot (by decide) rfl
def snap10362 : Tape 17 := R 4 (zero 1 (one 1 (zero 11 (one 12 (zero 1 (one 4 (zero 10 []))))))) (zero 10 [])
private theorem part10362 : Cert (table hook) (signal 7 5) 224 snap10138 snap10362 := by
  apply plain
  unfold Go
  decide +kernel
def snap10662 : Tape 17 := R 11 (zero 13 (one 4 (zero 1 (one 4 (zero 10 []))))) (one 6 (zero 2 (one 1 (zero 9 []))))
private theorem part10662 : Cert (table hook) (signal 7 5) 300 snap10362 snap10662 := by
  apply plain
  unfold Go
  decide +kernel
def snap10962 : Tape 17 := R 6 (zero 14 (one 2 (zero 1 (one 3 (zero 10 []))))) (zero 1 (one 9 (zero 10 [])))
private theorem part10962 : Cert (table hook) (signal 7 5) 300 snap10662 snap10962 := by
  apply plain
  unfold Go
  decide +kernel
def snap11262 : Tape 17 := R 13 (zero 13 (one 5 (zero 1 (one 3 (zero 10 []))))) (one 6 (zero 1 (one 2 (zero 9 []))))
private theorem part11262 : Cert (table hook) (signal 7 5) 300 snap10962 snap11262 := by
  apply plain
  unfold Go
  decide +kernel
def snap11562 : Tape 17 := R 5 (zero 16 (one 1 (zero 2 (one 3 (zero 1 (one 3 (zero 10 []))))))) (one 3 (zero 1 (one 1 (zero 9 []))))
private theorem part11562 : Cert (table hook) (signal 7 5) 300 snap11262 snap11562 := by
  apply plain
  unfold Go
  decide +kernel
def snap11862 : Tape 17 := R 6 (zero 1 (one 1 (zero 3 (one 3 (zero 1 (one 3 (zero 10 []))))))) (zero 1 (one 14 (zero 1 (one 3 (zero 9 [])))))
private theorem part11862 : Cert (table hook) (signal 7 5) 300 snap11562 snap11862 := by
  apply plain
  unfold Go
  decide +kernel
def snap12162 : Tape 17 := R 6 (zero 12 (one 1 (zero 4 (one 3 (zero 1 (one 3 (zero 10 []))))))) (zero 1 (one 1 (zero 1 (one 4 (zero 9 [])))))
private theorem part12162 : Cert (table hook) (signal 7 5) 300 snap11862 snap12162 := by
  apply plain
  unfold Go
  decide +kernel
def snap12462 : Tape 17 := R 6 (zero 11 (one 1 (zero 4 (one 4 (zero 1 (one 3 (zero 10 []))))))) (zero 1 (one 1 (zero 1 (one 4 (zero 9 [])))))
private theorem part12462 : Cert (table hook) (signal 7 5) 300 snap12162 snap12462 := by
  apply plain
  unfold Go
  decide +kernel
def snap12762 : Tape 17 := R 6 (one 1 (zero 3 (one 6 (zero 1 (one 3 (zero 10 [])))))) (zero 1 (one 12 (zero 1 (one 3 (zero 9 [])))))
private theorem part12762 : Cert (table hook) (signal 7 5) 300 snap12462 snap12762 := by
  apply plain
  unfold Go
  decide +kernel
def snap13062 : Tape 17 := R 5 (zero 11 (one 1 (zero 2 (one 8 (zero 1 (one 3 (zero 10 []))))))) (one 3 (zero 1 (one 1 (zero 9 []))))
private theorem part13062 : Cert (table hook) (signal 7 5) 300 snap12762 snap13062 := by
  apply plain
  unfold Go
  decide +kernel
def snap13362 : Tape 17 := R 1 (zero 6 (one 12 (zero 1 (one 3 (zero 10 []))))) (one 9 (zero 9 []))
private theorem part13362 : Cert (table hook) (signal 7 5) 300 snap13062 snap13362 := by
  apply plain
  unfold Go
  decide +kernel
def snap13662 : Tape 17 := R 7 (zero 5 (one 3 (zero 1 (one 3 (zero 10 []))))) (zero 1 (one 2 (zero 1 (one 6 (zero 1 (one 8 (zero 9 [])))))))
private theorem part13662 : Cert (table hook) (signal 7 5) 300 snap13362 snap13662 := by
  apply plain
  unfold Go
  decide +kernel
def snap13962 : Tape 17 := R 5 (zero 5 (one 1 (zero 6 (one 6 (zero 1 (one 3 (zero 10 []))))))) (one 3 (zero 1 (one 5 (zero 9 []))))
private theorem part13962 : Cert (table hook) (signal 7 5) 300 snap13662 snap13962 := by
  apply plain
  unfold Go
  decide +kernel
def snap14262 : Tape 17 := R 5 (zero 4 (one 1 (zero 3 (one 10 (zero 1 (one 3 (zero 10 []))))))) (one 6 (zero 1 (one 2 (zero 9 []))))
private theorem part14262 : Cert (table hook) (signal 7 5) 300 snap13962 snap14262 := by
  apply plain
  unfold Go
  decide +kernel
def snap14562 : Tape 17 := R 7 (zero 1 (one 3 (zero 10 []))) (one 13 (zero 2 (one 12 (zero 9 []))))
private theorem part14562 : Cert (table hook) (signal 7 5) 300 snap14262 snap14562 := by
  apply plain
  unfold Go
  decide +kernel
def endK : Tape 17 := R 4 (one 1 (zero 10 [])) (one 1 (zero 1 (one 28 (zero 9 []))))
private theorem part14609 : Cert (table hook) (signal 7 5) 47 snap14562 endK := by
  apply plain
  unfold Go
  decide +kernel
theorem badPath : Cert (table hook) (signal 7 5) 12947 out7 endK :=
  ((((((((((((((((((((((((((((((((((((((((((((((((((((((part1663.add part1787).add part1788).add part1962).add part2262).add part2562).add part2862).add part3162).add part3200).add part3201).add part3462).add part3741).add part3742).add part3762).add part4062).add part4362).add part4662).add part4962).add part5262).add part5562).add part5862).add part6162).add part6462).add part6762).add part7062).add part7362).add part7662).add part7962).add part8262).add part8562).add part8862).add part8924).add part8925).add part9162).add part9462).add part9762).add part10062).add part10137).add part10138).add part10362).add part10662).add part10962).add part11262).add part11562).add part11862).add part12162).add part12462).add part12762).add part13062).add part13362).add part13662).add part13962).add part14262).add part14562).add part14609)

theorem endKStopped : step (table hook) (view endK) = none := rfl

private theorem chain (m n i : ℕ) (eq : m+n=i) {x y z : Config 17}
    (a : run (table hook) x m = some y) (b : run (table hook) y n = some z) :
    run (table hook) x i = some z := by
  subst i
  rw [run_add,a]
  exact b

theorem wrongStop :
    run (table hook) (blank 10) 14609 = some (view endK) ∧ step (table hook) (view endK) = none :=
  ⟨chain 1662 12947 14609 (by decide) (coldSignal.trans (congrArg some out7View.symm)) badPath.dest, endKStopped⟩

theorem missesTwelve (t : ℕ) : run (table hook) (signal 7 3) t ≠ some (signal 7 5) := by
  rw [← out7View]
  exact badPath.never endKStopped (awaySafe _ (by decide)) t

end TM17.Split
#print axioms TM17.Split.wrongStop
#print axioms TM17.Split.missesTwelve

