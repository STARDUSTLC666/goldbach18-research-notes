import OrbitWord
set_option autoImplicit false
set_option maxHeartbeats 28000000
set_option maxRecDepth 16000
namespace TM17.Next.Orbit
variable {k : ℕ} {M : Machine k} {q : ℕ → Fin k} (h : Atlas M q chart)
include h
theorem cl0 : Clique q [95,255,233,253] :=
  ⟨⟨(fun ee => (h.diff 97 257 rfl (h.forward 96 256 rfl (h.forward 95 255 rfl ee)))),(fun ee => (h.diff 96 234 rfl (h.forward 95 233 rfl ee))),(fun ee => (h.diff 96 254 rfl (h.forward 95 253 rfl ee))),True.intro⟩,⟨⟨(fun ee => (h.diff 256 234 rfl (h.forward 255 233 rfl ee))),(fun ee => (h.diff 256 254 rfl (h.forward 255 253 rfl ee))),True.intro⟩,⟨⟨(fun ee => (h.diff 234 254 rfl (h.forward 233 253 rfl ee))),True.intro⟩,⟨True.intro,True.intro⟩⟩⟩⟩
theorem lb0 : 4 ≤ size M 0 :=
  h.lower 0 [95,255,233,253] ⟨rfl,rfl⟩ (cl0 h)

theorem cl1 : Clique q [182,222,39,74,287] :=
  ⟨⟨(fun ee => (h.diff 186 226 rfl (h.forward 185 225 rfl (h.forward 184 224 rfl (h.forward 183 223 rfl (h.forward 182 222 rfl ee)))))),(fun ee => (h.diff 183 40 rfl (h.forward 182 39 rfl ee))),(fun ee => (h.diff 183 75 rfl (h.forward 182 74 rfl ee))),(fun ee => (h.diff 183 288 rfl (h.forward 182 287 rfl ee))),True.intro⟩,⟨⟨(fun ee => (h.diff 223 40 rfl (h.forward 222 39 rfl ee))),(fun ee => (h.diff 223 75 rfl (h.forward 222 74 rfl ee))),(fun ee => (h.diff 223 288 rfl (h.forward 222 287 rfl ee))),True.intro⟩,⟨⟨(fun ee => (h.diff 40 75 rfl (h.forward 39 74 rfl ee))),(fun ee => (h.diff 40 288 rfl (h.forward 39 287 rfl ee))),True.intro⟩,⟨⟨(fun ee => (h.diff 76 289 rfl (h.forward 75 288 rfl (h.forward 74 287 rfl ee)))),True.intro⟩,⟨True.intro,True.intro⟩⟩⟩⟩⟩
theorem lb1 : 5 ≤ size M 1 :=
  h.lower 1 [182,222,39,74,287] ⟨rfl,rfl⟩ (cl1 h)

theorem cl2 : Clique q [161,316,41] :=
  ⟨⟨(fun ee => (h.diff 163 318 rfl (h.forward 162 317 rfl (h.forward 161 316 rfl ee)))),(fun ee => (h.diff 162 42 rfl (h.forward 161 41 rfl ee))),True.intro⟩,⟨⟨(fun ee => (h.diff 317 42 rfl (h.forward 316 41 rfl ee))),True.intro⟩,⟨True.intro,True.intro⟩⟩⟩
theorem lb2 : 3 ≤ size M 2 :=
  h.lower 2 [161,316,41] ⟨rfl,rfl⟩ (cl2 h)

theorem cl3 : Clique q [147,216,167] :=
  ⟨⟨(fun ee => (h.diff 153 222 rfl (h.forward 152 221 rfl (h.forward 151 220 rfl (h.forward 150 219 rfl (h.forward 149 218 rfl (h.forward 148 217 rfl (h.forward 147 216 rfl ee)))))))),(fun ee => (h.diff 152 172 rfl (h.forward 151 171 rfl (h.forward 150 170 rfl (h.forward 149 169 rfl (h.forward 148 168 rfl (h.forward 147 167 rfl ee))))))),True.intro⟩,⟨⟨(fun ee => (h.diff 221 172 rfl (h.forward 220 171 rfl (h.forward 219 170 rfl (h.forward 218 169 rfl (h.forward 217 168 rfl (h.forward 216 167 rfl ee))))))),True.intro⟩,⟨True.intro,True.intro⟩⟩⟩
theorem lb3 : 3 ≤ size M 3 :=
  h.lower 3 [147,216,167] ⟨rfl,rfl⟩ (cl3 h)

theorem cl4 : Clique q [103,43,177] :=
  ⟨⟨(fun ee => (h.diff 104 44 rfl (h.forward 103 43 rfl ee))),(fun ee => (h.diff 104 178 rfl (h.forward 103 177 rfl ee))),True.intro⟩,⟨⟨(fun ee => (h.diff 44 178 rfl (h.forward 43 177 rfl ee))),True.intro⟩,⟨True.intro,True.intro⟩⟩⟩
theorem lb4 : 3 ≤ size M 4 :=
  h.lower 4 [103,43,177] ⟨rfl,rfl⟩ (cl4 h)

theorem cl5 : Clique q [25,290] :=
  ⟨⟨(fun ee => (h.diff 26 291 rfl (h.forward 25 290 rfl ee))),True.intro⟩,⟨True.intro,True.intro⟩⟩
theorem lb5 : 2 ≤ size M 5 :=
  h.lower 5 [25,290] ⟨rfl,rfl⟩ (cl5 h)

theorem cl6 : Clique q [1,91,79,285] :=
  ⟨⟨(fun ee => (h.diff 4 94 rfl (h.forward 3 93 rfl (h.forward 2 92 rfl (h.forward 1 91 rfl ee))))),(fun ee => (h.diff 2 80 rfl (h.forward 1 79 rfl ee))),(fun ee => (h.diff 2 286 rfl (h.forward 1 285 rfl ee))),True.intro⟩,⟨⟨(fun ee => (h.diff 92 80 rfl (h.forward 91 79 rfl ee))),(fun ee => (h.diff 92 286 rfl (h.forward 91 285 rfl ee))),True.intro⟩,⟨⟨(fun ee => (h.diff 80 286 rfl (h.forward 79 285 rfl ee))),True.intro⟩,⟨True.intro,True.intro⟩⟩⟩⟩
theorem lb6 : 4 ≤ size M 6 :=
  h.lower 6 [1,91,79,285] ⟨rfl,rfl⟩ (cl6 h)

theorem cl7 : Clique q [94,254,38,104,144,315] :=
  ⟨⟨(fun ee => (h.diff 97 257 rfl (h.forward 96 256 rfl (h.forward 95 255 rfl (h.forward 94 254 rfl ee))))),(fun ee => (h.diff 95 39 rfl (h.forward 94 38 rfl ee))),(fun ee => (h.diff 95 105 rfl (h.forward 94 104 rfl ee))),(fun ee => (h.diff 95 145 rfl (h.forward 94 144 rfl ee))),(fun ee => (h.diff 95 316 rfl (h.forward 94 315 rfl ee))),True.intro⟩,⟨⟨(fun ee => (h.diff 255 39 rfl (h.forward 254 38 rfl ee))),(fun ee => (h.diff 255 105 rfl (h.forward 254 104 rfl ee))),(fun ee => (h.diff 255 145 rfl (h.forward 254 144 rfl ee))),(fun ee => (h.diff 255 316 rfl (h.forward 254 315 rfl ee))),True.intro⟩,⟨⟨(fun ee => (h.diff 40 106 rfl (h.forward 39 105 rfl (h.forward 38 104 rfl ee)))),(fun ee => (h.diff 40 146 rfl (h.forward 39 145 rfl (h.forward 38 144 rfl ee)))),(fun ee => (h.diff 39 316 rfl (h.forward 38 315 rfl ee))),True.intro⟩,⟨⟨(fun ee => (h.diff 106 146 rfl (h.forward 105 145 rfl (h.forward 104 144 rfl ee)))),(fun ee => (h.diff 105 316 rfl (h.forward 104 315 rfl ee))),True.intro⟩,⟨⟨(fun ee => (h.diff 145 316 rfl (h.forward 144 315 rfl ee))),True.intro⟩,⟨True.intro,True.intro⟩⟩⟩⟩⟩⟩
theorem lb7 : 6 ≤ size M 7 :=
  h.lower 7 [94,254,38,104,144,315] ⟨rfl,rfl⟩ (cl7 h)

theorem deny00000006 (z7 : size M 7 ≤ 6) : False := by
  have u1 : q 8=q 94 := Classical.byContradiction (fun nn => (h.fill 7 [94,254,38,104,144,315] ⟨rfl,rfl⟩ (cl7 h) z7 8 rfl ⟨nn,(fun ee => (h.diff 11 257 rfl (h.forward 10 256 rfl (h.forward 9 255 rfl (h.forward 8 254 rfl ee))))),(fun ee => (h.diff 9 39 rfl (h.forward 8 38 rfl ee))),(fun ee => (h.diff 9 105 rfl (h.forward 8 104 rfl ee))),(fun ee => (h.diff 9 145 rfl (h.forward 8 144 rfl ee))),(fun ee => (h.diff 9 316 rfl (h.forward 8 315 rfl ee))),True.intro⟩))
  have u7 : q 57=q 104 := Classical.byContradiction (fun nn => (h.fill 7 [94,254,38,104,144,315] ⟨rfl,rfl⟩ (cl7 h) z7 57 rfl ⟨(fun ee => (h.diff 58 9 rfl (h.forward 57 8 rfl (Eq.trans ee (Eq.symm u1))))),(fun ee => (h.diff 58 255 rfl (h.forward 57 254 rfl ee))),(fun ee => (h.diff 59 40 rfl (h.forward 58 39 rfl (h.forward 57 38 rfl ee)))),nn,(fun ee => (h.diff 59 146 rfl (h.forward 58 145 rfl (h.forward 57 144 rfl ee)))),(fun ee => (h.diff 58 316 rfl (h.forward 57 315 rfl ee))),True.intro⟩))
  have u50 : q 185=q 144 := Classical.byContradiction (fun nn => (h.fill 7 [94,254,38,104,144,315] ⟨rfl,rfl⟩ (cl7 h) z7 185 rfl ⟨(fun ee => (h.diff 186 9 rfl (h.forward 185 8 rfl (Eq.trans ee (Eq.symm u1))))),(fun ee => (h.diff 186 255 rfl (h.forward 185 254 rfl ee))),(fun ee => (h.diff 187 40 rfl (h.forward 186 39 rfl (h.forward 185 38 rfl ee)))),(fun ee => (h.diff 187 59 rfl (h.forward 186 58 rfl (h.forward 185 57 rfl (Eq.trans ee (Eq.symm u7)))))),nn,(fun ee => (h.diff 186 316 rfl (h.forward 185 315 rfl ee))),True.intro⟩))
  have u63 : q 221=q 144 := Classical.byContradiction (fun nn => (h.fill 7 [94,254,38,104,144,315] ⟨rfl,rfl⟩ (cl7 h) z7 221 rfl ⟨(fun ee => (h.diff 222 9 rfl (h.forward 221 8 rfl (Eq.trans ee (Eq.symm u1))))),(fun ee => (h.diff 222 255 rfl (h.forward 221 254 rfl ee))),(fun ee => (h.diff 223 40 rfl (h.forward 222 39 rfl (h.forward 221 38 rfl ee)))),(fun ee => (h.diff 223 59 rfl (h.forward 222 58 rfl (h.forward 221 57 rfl (Eq.trans ee (Eq.symm u7)))))),nn,(fun ee => (h.diff 222 316 rfl (h.forward 221 315 rfl ee))),True.intro⟩))
  have u64 : q 185=q 221 := (Eq.trans (Eq.symm (Eq.symm u50)) (Eq.symm u63))
  have u65 : q 186=q 222 := (h.forward 185 221 rfl u64)
  have u66 : q 187=q 223 := (h.forward 186 222 rfl u65)
  have u67 : q 188=q 224 := (h.forward 187 223 rfl u66)
  have u68 : q 189=q 225 := (h.forward 188 224 rfl u67)
  have u69 : q 225=q 94 := Classical.byContradiction (fun nn => (h.fill 7 [94,254,38,104,144,315] ⟨rfl,rfl⟩ (cl7 h) z7 225 rfl ⟨nn,(fun ee => (h.diff 228 257 rfl (h.forward 227 256 rfl (h.forward 226 255 rfl (h.forward 225 254 rfl ee))))),(fun ee => (h.diff 226 39 rfl (h.forward 225 38 rfl ee))),(fun ee => (h.diff 226 58 rfl (h.forward 225 57 rfl (Eq.trans ee (Eq.symm u7))))),(fun ee => (h.diff 226 186 rfl (h.forward 225 185 rfl (Eq.trans ee (Eq.symm u50))))),(fun ee => (h.diff 226 316 rfl (h.forward 225 315 rfl ee))),True.intro⟩))
  have u70 : q 8=q 189 := (Eq.trans (Eq.trans (Eq.symm (Eq.symm u1)) (Eq.symm u69)) (Eq.symm u68))
  exact (h.fill 7 [94,254,38,104,144,315] ⟨rfl,rfl⟩ (cl7 h) z7 7 rfl ⟨(fun ee => (h.diff 189 9 rfl (Eq.trans (Eq.symm u70) (h.forward 7 8 rfl (Eq.trans ee (Eq.symm u1)))))),(fun ee => (h.diff 189 255 rfl (Eq.trans (Eq.symm u70) (h.forward 7 254 rfl ee)))),(fun ee => (h.diff 189 39 rfl (Eq.trans (Eq.symm u70) (h.forward 7 38 rfl ee)))),(fun ee => (h.diff 189 58 rfl (Eq.trans (Eq.symm u70) (h.forward 7 57 rfl (Eq.trans ee (Eq.symm u7)))))),(fun ee => (h.diff 189 186 rfl (Eq.trans (Eq.symm u70) (h.forward 7 185 rfl (Eq.trans ee (Eq.symm u50)))))),(fun ee => (h.diff 189 316 rfl (Eq.trans (Eq.symm u70) (h.forward 7 315 rfl ee)))),True.intro⟩)

end TM17.Next.Orbit
#print axioms TM17.Next.Orbit.deny00000006
