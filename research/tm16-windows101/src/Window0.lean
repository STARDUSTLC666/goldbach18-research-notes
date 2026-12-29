import WindowExclude
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 25000
namespace Windows

theorem separated0 : Cluster sample0 := by unfold Cluster; decide +kernel

theorem deny0 : Impossible sample0 := by
  intro m q co inj surj base
  let p : Counter := ⟨sample0,m,q,co,inj,surj⟩
  have a : Base p := ⟨base⟩
  checkWindow p a "cut0.cert"

theorem forbidden0 (m : Machine 16) (q : Q) : ¬ Consistent sample0 m q :=
  exclude separated0 deny0
end Windows
#print axioms Windows.forbidden0
