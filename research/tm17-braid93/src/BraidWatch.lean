import BraidGuard
/-! A first written marker and a missing transition are distinct.
The two events determine a full row, even if the machine later halts. -/
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 9000
namespace TM17.Braid.Watch
open Split (mark)
variable {p q n : ℕ}

def raw (p q : ℕ) := march p [] (field q [])
theorem same (hp : 1≤p) (q : ℕ) : width (raw p q)=p+q+6 := by
  obtain ⟨k,rfl⟩ : ∃ k,p=k+1 := ⟨p-1,by omega⟩
  simp [width,raw,march,L,field,one,rep_succ]
  omega

theorem withCell (p q : ℕ) : extra (raw p q)=pair p q [] [] := by
  simp [extra,raw,march,field,pair,L,one]

theorem leftPath (hp : 2≤p) (bad : ¬ p.Prime) (q : ℕ) :
    Path (pair p q [] []) (pair (p-1) (q+1) [] []) := by
  obtain ⟨ha,le⟩ := positive hp bad
  have g : Go M (leftTime p) (raw p q) (raw (p-1) (q+1)) :=
    (left stopWord hp [] (field q [])).plus
      ((inside stopWord ha le [false] (one q [false])).plus
        (cross stopWord hp [] (field q [])))
  rw [←withCell,←withCell]
  exact add g (by rw [same (by omega),same (by omega)];omega)

def last (p q : ℕ) := R (k:=17) 2 (one (q+1) (false::back p [])) [false]
def returnTo (p q : ℕ) := L (k:=17) 4 (false::one (q+1) (false::back p [])) []
theorem rightPath (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime) :
    Path (pair p q [] []) (pair (p-1) (q+1) [] []) := by
  obtain ⟨ha,le⟩ := positive hq bad
  have g : Go M (bothCost p q+mark q) (raw p q) (last p q) :=
    (right stopWord hp hq [] []).plus (toEnd stopWord ha le (back p []) [])
  have h := hp.two_le
  have a := add g (by rw [same (by omega)];simp [width,last,R,one,back];omega)
  have b : Path (extra (last p q)) (extra (returnTo p q)) := ⟨2,rfl⟩
  have c : Go M (2+q+5) (returnTo p q) (raw (p-1) (q+1)) := by
    let x := false::back p []
    let y := true::[false]
    have pre : Go M 2 (returnTo p q) (L 15 (one q x) y) := rfl
    have scan := Go.sweepL (show act M 15 true=some (true,false,15) from rfl) q x y
    unfold y at scan
    rw [rep_push] at scan
    exact (pre.plus scan).plus (cross stopWord h [] (field q []))
  have d := add c (by rw [same (by omega)];simp [width,returnTo,L,one,back];omega)
  rw [←withCell,←withCell]
  exact (a.trans b).trans d

theorem next (hp : 2≤p) (hq : 2≤q) (bad : ¬(p.Prime ∧ q.Prime)) :
    Path (pair p q [] []) (pair (p-1) (q+1) [] []) := by
  by_cases h : p.Prime
  · exact rightPath h hq (fun x => bad ⟨h,x⟩)
  · exact leftPath hp h q

theorem hit (hp : p.Prime) (hq : q.Prime) :
    Path (pair p q [] []) (front p q [] []) := by
  have g := right stopWord hp hq.two_le [] []
  rw [(test stopWord hq.two_le [] []).1.zero.mpr hq] at g
  change Go M _ (raw p q) _ at g
  have a := add g (by rw [same (Nat.le_trans (by decide) hp.two_le)]
                      simp [width,gate,R,one,back,rep_zero];omega)
  rw [←withCell]
  exact a.trans ⟨1,rfl⟩

theorem endPath (q : ℕ) : Path (pair 1 q [] []) (drain q [] []) := by
  let u : T := R 16 [true,true,false,false] (false::field q [])
  have g : Go M 6 (raw 1 q) u := rfl
  have a := add g (by rw [same le_rfl];simp [width,u,R,field,one];omega)
  rw [←withCell]
  have eq : extra u=drain q [] [] := by simp [extra,u,R,field,one,drain]
  rw [← eq]
  exact a

def Success (n : ℕ) := ∃ i j, Path (pair (n-2) 2 [] []) (front i j [] [])
def Miss (n : ℕ) := ∃ u, Path (pair (n-2) 2 [] []) (drain u [] [])
def Part (p q : ℕ) := ∃ i j : ℕ, i.Prime ∧ j.Prime ∧ i+j=p+q ∧ i≤p

theorem process (hp : 1≤p) (hq : 2≤q) :
    (Part p q ∧ ∃ i j, Path (pair p q [] []) (front i j [] [])) ∨
    (¬Part p q ∧ ∃ u, Path (pair p q [] []) (drain u [] [])) := by
  induction p generalizing q with
  | zero => omega
  | succ p ih =>
    by_cases eq : p=0
    · subst p
      refine Or.inr ⟨?_,q,endPath q⟩
      rintro ⟨_,_,h,_,_,_⟩
      have := h.two_le
      omega
    by_cases ok : (p+1).Prime ∧ q.Prime
    · exact Or.inl ⟨⟨p+1,q,ok.1,ok.2,rfl,le_rfl⟩,p+1,q,hit ok.1 ok.2⟩
    have g : Path (pair (p+1) q [] []) (pair p (q+1) [] []) := next (by omega) hq ok
    rcases ih (q:=q+1) (by omega) (by omega) with
      ⟨⟨a,b,ha,hb,_,_⟩,i,j,z⟩ | ⟨no,u,z⟩
    · exact Or.inl ⟨⟨a,b,ha,hb,by omega,by omega⟩,i,j,g.trans z⟩
    · refine Or.inr ⟨?_,u,g.trans z⟩
      rintro ⟨a,b,ha,hb,e,le⟩
      by_cases h : a=p+1
      · exact ok ⟨h ▸ ha,(show b=q by omega) ▸ hb⟩
      · exact no ⟨a,b,ha,hb,by omega,by omega⟩

theorem disjoint (s : Success n) (h : Miss n) : False := by
  obtain ⟨i,j,g⟩ := s
  obtain ⟨u,v⟩ := h
  have e := Path.unique g v (by rfl) (by rfl)
  have : (14 : Fin 17)=16 := congrArg Tape.s e
  contradiction

theorem rowIff (hn : 4≤n) :
    (Success n ↔ Has n) ∧ (Miss n ↔ ¬Has n) := by
  rcases process (p:=n-2) (q:=2) (by omega) le_rfl with ⟨⟨a,b,ha,hb,_,_⟩,s⟩|⟨x,m⟩
  · have h : Has n := ⟨a,b,ha,hb,by omega⟩
    exact ⟨iff_of_true s h,iff_of_false (disjoint s) (not_not.mpr h)⟩
  · have h : ¬Has n := by
      rintro ⟨a,b,ha,hb,_⟩
      have := hb.two_le
      exact x ⟨a,b,ha,hb,by omega,by omega⟩
    exact ⟨iff_of_false (fun s => disjoint s m) h,iff_of_true m h⟩

end TM17.Braid.Watch
#print axioms TM17.Braid.Watch.rowIff
