import C41TraceA
import C41TraceB
import C41TestCore
import C41TestIn
import C41TestY
import C41TestZR
import C41TestZL

namespace Goldbach18F12.Clean34.Low41
open Ctrl38 Room39 Cell Blank40
open Boot37
variable {k : ℕ} {M : Machine k} {X Y z β : Fin k}
variable (c : Fresh12Clean M) (S : Setting c X Y z)
variable (boot : reaches M (β,fun _ => false) (pair c.qO 2 2))
include S

theorem internal_skip {t : Fin k} {i j : Bool} (h : t ∈ Boot37.inner c)
    (x : act M X false = some (i,j,t)) : (chart c X Y z).x = skip := by
  change encode c X Y z (act M X false) = skip
  cases q : encode c X Y z (act M X false) with
  | skip => rfl
  | jam => exact False.elim (Room39.no_jam c _ q)
  | hit a b u =>
    have f := (parsed c S).mp q
    have e : label c X Y z u=t := by grind
    exact False.elim (clear_internal c S u (e.symm ▸ h))

include boot

theorem banRX (o : act M c.qO false = some (true,false,X))
    (x : act M X false = some (true,true,X)) : False := by
  have g := filter_ok c S boot checkRX ((parsed c S (t:=.X)).mpr o)
    ((parsed c S (t:=.X)).mpr x)
  contradiction

theorem banLX (o : act M c.qO false = some (true,true,X))
    (x : act M X false = some (true,false,X)) : False := by
  have g := filter_ok c S boot checkLX ((parsed c S (t:=.X)).mpr o)
    ((parsed c S (t:=.X)).mpr x)
  contradiction

theorem banRP (o : act M c.qO false = some (true,false,X))
    (x : act M X false = some (true,true,c.qP)) : False := by
  have g := filter_ok c S boot checkRP ((parsed c S (t:=.X)).mpr o)
    ((parsed c S (t:=.P)).mpr x)
  contradiction

theorem banLP (o : act M c.qO false = some (true,true,X))
    (x : act M X false = some (true,false,c.qP)) : False := by
  have g := filter_ok c S boot checkLP ((parsed c S (t:=.X)).mpr o)
    ((parsed c S (t:=.P)).mpr x)
  have lost (h : Lost c (box c.qO [] false [])) : False :=
    lost_all c S h (lost_P c x) ⟨β,boot⟩
  simp only [omitLP,chart,beq_iff_eq,parsed c S,label] at g
  exact lost (stop35 c o g x)

theorem banLA (o : act M c.qO false = some (true,false,X))
    (x : act M X false = some (true,false,c.qA)) : False := by
  have g := filter_ok c S boot checkLA ((parsed c S (t:=.X)).mpr o)
    (internal_skip c S (by simp [Boot37.inner]) x)
  have lost (h : Lost c (box c.qO [] false [])) : False :=
    lost_all c S h (to_inner c _ (by simp [Boot37.inner]) x) ⟨β,boot⟩
  simp only [omitLA,chart,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,parsed c S,label,and_assoc] at g
  rcases g with ⟨p,u,v,w⟩|⟨p,v,w⟩
  · exact lost (stop29 c o p x u v w)
  · exact lost (stop30 c o p x v w)

theorem banLK (o : act M c.qO false = some (true,true,X))
    (x : act M X false = some (true,false,c.qK)) : False := by
  have g := filter_ok c S boot checkLK ((parsed c S (t:=.X)).mpr o)
    (internal_skip c S (by simp [Boot37.inner]) x)
  have lost (h : Lost c (box c.qO [] false [])) : False :=
    lost_all c S h (to_inner c _ (by simp [Boot37.inner]) x) ⟨β,boot⟩
  simp only [omitLK,chart,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,parsed c S,label,or_assoc] at g
  rcases g with p|⟨p,u⟩|p|⟨p,v⟩
  · exact lost (stop31 c o p x)
  · exact lost (stop32 c S o p x u)
  · exact lost (stop33 c o p x)
  · exact lost (stop34 c S o p x v)

theorem banRY (o : act M c.qO false = some (true,false,X))
    (x : act M X false = some (true,true,Y)) : False := by
  have g := filter_ok c S boot checkRY ((parsed c S (t:=.X)).mpr o)
    ((parsed c S (t:=.Y)).mpr x)
  contradiction

theorem banLY (o : act M c.qO false = some (true,true,X))
    (x : act M X false = some (true,false,Y)) : False := by
  have g := filter_ok c S boot checkLY ((parsed c S (t:=.X)).mpr o)
    ((parsed c S (t:=.Y)).mpr x)
  have lost (h : Lost c (box c.qO [] false [])) : False :=
    lost_all c S h (lost_Y c S x) ⟨β,boot⟩
  simp only [omitLY,chart,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,parsed c S,label,and_assoc,or_assoc] at g
  rcases g with ⟨v,w⟩|⟨p,v,w⟩|⟨v,w⟩|⟨p,v,w⟩|⟨p,v⟩|⟨u,v,w⟩|⟨u,v⟩
  · exact lost (stop12 c o x v w)
  · exact lost (stop13 c o p x v w)
  · exact lost (stop14 c o x v w)
  · exact lost (stop15 c o p x v w)
  · exact lost (stop16 c o p x v)
  · exact lost (stop17 c S o x u v w)
  · exact lost (stop18 c o x u v)

theorem banRZ (o : act M c.qO false = some (true,false,X))
    (x : act M X false = some (true,true,z)) : False := by
  have g := filter_ok c S boot checkRZ ((parsed c S (t:=.X)).mpr o)
    ((parsed c S (t:=.Z)).mpr x)
  have lost (h : Lost c (box c.qO [] false [])) : False :=
    lost_all c S h (to_stop c S.leg x) ⟨β,boot⟩
  simp only [omitRZ,chart,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,parsed c S,label,and_assoc,or_assoc] at g
  rcases g with ⟨v,w⟩|⟨v,w⟩|⟨v,w⟩|⟨v,w⟩|⟨v,w⟩|⟨p,v,w⟩|w|⟨p,w⟩|w|⟨p,w⟩|⟨v,w⟩|⟨p,u,v⟩
  · exact lost (stop0 c o x v w)
  · exact lost (stop1 c o x v w)
  · exact lost (stop2 c S o x v w)
  · exact lost (stop3 c o x v w)
  · exact lost (stop4 c o x v w)
  · exact lost (stop5 c o p x v w)
  · exact lost (stop6 c o x w)
  · exact lost (stop7 c o p x w)
  · exact lost (stop8 c o x w)
  · exact lost (stop9 c o p x w)
  · exact lost (stop10 c S o x v w)
  · exact stop11 c S p u v

theorem banLZ (o : act M c.qO false = some (true,true,X))
    (x : act M X false = some (true,false,z)) : False := by
  have g := filter_ok c S boot checkLZ ((parsed c S (t:=.X)).mpr o)
    ((parsed c S (t:=.Z)).mpr x)
  have lost (h : Lost c (box c.qO [] false [])) : False :=
    lost_all c S h (to_stop c S.leg x) ⟨β,boot⟩
  simp only [omitLZ,chart,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,parsed c S,label,and_assoc,or_assoc] at g
  rcases g with ⟨v,w⟩|⟨v,w⟩|⟨v,w⟩|⟨v,w⟩|⟨p,v,w⟩|⟨v,w⟩|⟨p,v,w⟩|⟨u,v,w⟩|⟨p,w⟩|⟨u,v,w⟩
  · exact lost (stop19 c o x v w)
  · exact lost (stop20 c o x v w)
  · exact lost (stop21 c o x v w)
  · exact lost (stop22 c o x v w)
  · exact lost (stop23 c o p x v w)
  · exact lost (stop24 c o x v w)
  · exact lost (stop25 c o p x v w)
  · exact lost (stop26 c S o x u v w)
  · exact lost (stop27 c o p x w)
  · exact lost (stop28 c S o x u v w)

end Goldbach18F12.Clean34.Low41
#print axioms Goldbach18F12.Clean34.Low41.banRX
#print axioms Goldbach18F12.Clean34.Low41.banLX
#print axioms Goldbach18F12.Clean34.Low41.banRP
#print axioms Goldbach18F12.Clean34.Low41.banLP
#print axioms Goldbach18F12.Clean34.Low41.banLA
#print axioms Goldbach18F12.Clean34.Low41.banLK
#print axioms Goldbach18F12.Clean34.Low41.banRY
#print axioms Goldbach18F12.Clean34.Low41.banLY
#print axioms Goldbach18F12.Clean34.Low41.banRZ
#print axioms Goldbach18F12.Clean34.Low41.banLZ
