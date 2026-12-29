import WindowExclude
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 25000
namespace Windows

theorem separated2 : Cluster sample2 := by unfold Cluster; decide +kernel

theorem deny2 : Impossible sample2 := by
  intro m q co inj surj base
  let p : Counter := ⟨sample2,m,q,co,inj,surj⟩
  have a : Base p := ⟨base⟩
  checkWindow p a "cut2.cert"

theorem forbidden2 (m : Machine 16) (q : Q) : ¬ Consistent sample2 m q :=
  exclude separated2 deny2
end Windows
#print axioms Windows.forbidden2
