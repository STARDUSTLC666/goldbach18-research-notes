import WindowExclude
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 25000
namespace Windows

theorem separated5 : Cluster sample5 := by unfold Cluster; decide +kernel

theorem deny5 : Impossible sample5 := by
  intro m q co inj surj base
  let p : Counter := ⟨sample5,m,q,co,inj,surj⟩
  have a : Base p := ⟨base⟩
  checkWindow p a "cut5.cert"

theorem forbidden5 (m : Machine 16) (q : Q) : ¬ Consistent sample5 m q :=
  exclude separated5 deny5
end Windows
#print axioms Windows.forbidden5
