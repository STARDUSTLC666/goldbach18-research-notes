import WindowExclude
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 25000
namespace Windows

theorem separated3 : Cluster sample3 := by unfold Cluster; decide +kernel

theorem deny3 : Impossible sample3 := by
  intro m q co inj surj base
  let p : Counter := ⟨sample3,m,q,co,inj,surj⟩
  have a : Base p := ⟨base⟩
  checkWindow p a "cut3.cert"

theorem forbidden3 (m : Machine 16) (q : Q) : ¬ Consistent sample3 m q :=
  exclude separated3 deny3
end Windows
#print axioms Windows.forbidden3
