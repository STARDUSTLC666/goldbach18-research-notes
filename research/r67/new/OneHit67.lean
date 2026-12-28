import One0Graph67
import Hits67
set_option autoImplicit false
set_option maxHeartbeats 45000000
set_option maxRecDepth 30000
namespace Goldbach18.Hits67
open Masks61 Cross49 Four62 Graph63 Count64 Cuts64 Rows65 Check67

def one67Data : List Cert := one0

theorem one67Checked : one67Data.all (Check67.verify .one)=true := one0Ok

def one67Rows : Rows :=
  [((45,27,5,45),9444732965739290427391),
   ((48,25,47,41),9444732965739290427391),
   ((52,25,17,51),9444732965739290427391),
   ((52,25,37,51),9444732965739290427391),
   ((52,25,53,51),9444732965739290427391),
   ((52,45,25,51),9444732965739290427391)]

theorem one67Masks : covers one67Data one67Rows=true := by decide +kernel

theorem one67Reject : Rejects .one one67Rows :=
  absent one67Checked one67Masks

theorem one67Keys : keys one67Rows=Sets66.tail6 := by decide +kernel
theorem one67Full : one67Rows.all (fun x => x.2 == RMask64.full)=true := by decide +kernel

end Goldbach18.Hits67
#print axioms Goldbach18.Hits67.one67Checked
#print axioms Goldbach18.Hits67.one67Masks
#print axioms Goldbach18.Hits67.one67Reject
#print axioms Goldbach18.Hits67.one67Keys
#print axioms Goldbach18.Hits67.one67Full
