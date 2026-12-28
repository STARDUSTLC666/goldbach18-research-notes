import FinishMask64
/-! Independent verification of the end masks. This module does not
assume or assert completeness of the listed rows. -/
set_option autoImplicit false
set_option maxHeartbeats 21000000
set_option maxRecDepth 13000
namespace Goldbach18.FinishMask64
open Cross49 Masks61 RMask64

def fastTail : Table :=
  [((23,64,22,17),35184372088832),
   ((23,64,23,23),35184372088832),
   ((23,64,23,43),35184372088832),
   ((23,64,23,45),175921860444160),
   ((38,64,23,23),35184372088832),
   ((38,64,23,43),35184372088832),
   ((38,64,23,45),175921860444160),
   ((40,64,23,23),35184372088832),
   ((40,64,23,43),35184372088832),
   ((40,64,23,45),175921860444160),
   ((43,64,23,5),1178676464975872),
   ((43,64,23,23),35184372088832),
   ((43,64,23,43),35184372088832),
   ((43,64,23,45),175921860444160),
   ((43,64,44,5),9444732965739290427391),
   ((43,64,44,23),32),
   ((43,64,50,5),9444732965739290427391),
   ((43,64,50,23),32),
   ((45,64,22,17),9444732965739290427391),
   ((45,64,22,23),131072),
   ((45,64,23,17),4194304),
   ((45,64,23,23),35184372088832),
   ((45,64,23,43),35184372088832),
   ((45,64,23,45),175921860444192),
   ((47,64,23,23),35184372088832),
   ((47,64,23,43),35184372088832),
   ((47,64,23,45),175921860444160),
   ((49,64,23,23),35184372088832),
   ((49,64,23,43),35184372088832),
   ((49,64,23,45),175921860444160)]

theorem fastComplete : exhausts .fast fastTail=true := by decide +kernel

theorem fastGone {w : Word} {z : Fin 18} (h : w ∈ space (plan .fast true true))
    (inside : ∃ u ∈ fastTail, row w=u.1 ∧ u.2.testBit (w 34).val=true) :
    ¬Valid (machine w) 14 z :=
  done (R:=fastTail) (s:=.fast) (w:=w) (z:=z) fastComplete h inside

def midTail : Table :=
  [((13,64,22,23),70373039144960),
   ((23,64,22,17),35184372088832),
   ((23,64,22,23),70373039144960),
   ((30,64,22,23),70373039144960),
   ((32,64,22,23),70373039144960),
   ((34,64,22,23),70373039144960),
   ((36,64,22,23),70373039144960),
   ((38,64,22,23),70373039144960),
   ((40,64,22,23),70373039144960),
   ((43,64,23,5),1161084278931456),
   ((43,64,44,5),9444732965739290427391),
   ((43,64,50,5),9444732965739290427391),
   ((44,64,22,23),70373039144960),
   ((44,64,23,23),35184372088832),
   ((44,64,23,43),35184372088832),
   ((45,64,22,17),9444732965739290427391),
   ((45,64,22,23),36893558520458641408),
   ((46,64,23,45),32),
   ((47,64,22,23),70373039144960),
   ((49,64,22,23),70373039144960),
   ((50,64,22,23),70373039144960),
   ((59,49,23,48),2251799813685248)]

theorem midComplete : exhausts .mid midTail=true := by decide +kernel

theorem midGone {w : Word} {z : Fin 18} (h : w ∈ space (plan .mid true true))
    (inside : ∃ u ∈ midTail, row w=u.1 ∧ u.2.testBit (w 34).val=true) :
    ¬Valid (machine w) 14 z :=
  done (R:=midTail) (s:=.mid) (w:=w) (z:=z) midComplete h inside

end Goldbach18.FinishMask64
#print axioms Goldbach18.FinishMask64.fastComplete
#print axioms Goldbach18.FinishMask64.midComplete
#print axioms Goldbach18.FinishMask64.fastGone
#print axioms Goldbach18.FinishMask64.midGone
