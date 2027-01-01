import TmGoldbach17BlankSearch
/-!
# Trial division with a delayed return
The nineteen single-cell requirements are from the accepted solution by
dukedomlyx with OpenAI Codex (18907f35). The delayed return uses the
two-instruction observation of the 16-state odd-row machine in R98.
-/
set_option autoImplicit false
namespace TM16.Nine
open ZeroStart

structure Bare {σ : Type} (P : Rules σ) (q : Labels σ) (c : Code) : Prop where
  count : P q.i c.x = some (c.z,true,q.l)
  leave : P q.i (!c.x) = some (!c.x,true,q.a)
  initialRun : P q.l c.r = some (!c.z,true,q.l)
  middle : P q.l (!c.r) = some (c.w,true,q.f)
  advance : P q.f c.v = some (!c.w,true,q.f)
  turn : P q.f (!c.v) = some (c.u,false,q.m)
  reenter : P q.m (!c.w) = some (!c.v,false,q.g)
  erase : P q.b c.u = some (!c.w,true,q.b)
  beginTrial : P q.b (!c.u) = some (!c.u,false,q.entry)
  first : P q.entry (!c.w) = some (!c.v,false,q.g)
  restoreR : P q.g (!c.w) = some (c.v,false,q.g)
  divide : P q.g c.w = some (!c.r,false,q.h)
  restoreL : P q.h (!c.z) = some (c.r,false,q.h)
  again : P q.h c.z = some (c.r,false,q.i)
  finishL : P q.a c.r = some (c.x,true,q.a)
  see : P q.a (!c.r) = some (c.z,true,q.k)
  enterNext : P q.k c.v = some (c.w,true,q.n)
  clear : P q.n c.v = some (!c.w,true,q.n)
  last : P q.n (!c.v) = some (!c.w,true,q.b)


structure Counter {σ : Type} (P : Rules σ) (q : Labels σ) (c : Code) : Prop extends Bare P q c where
  wrap : ∃ y, P q.m c.w = some (c.w,true,y) ∧ P y c.u = some (!c.w,true,q.b)

end TM16.Nine
