import WindowExclude
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 25000
namespace Windows

theorem separated4 : Cluster sample4 := by unfold Cluster; decide +kernel

theorem deny4 : Impossible sample4 := by
  intro m q co inj surj base
  let p : Counter := ⟨sample4,m,q,co,inj,surj⟩
  have a : Base p := ⟨base⟩
  checkWindow p a "cut4.cert"

theorem forbidden4 (m : Machine 16) (q : Q) : ¬ Consistent sample4 m q :=
  exclude separated4 deny4
end Windows
#print axioms Windows.forbidden4
