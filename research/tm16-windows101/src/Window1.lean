import WindowExclude
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 25000
namespace Windows

theorem separated1 : Cluster sample1 := by unfold Cluster; decide +kernel

theorem deny1 : Impossible sample1 := by
  intro m q co inj surj base
  let p : Counter := ⟨sample1,m,q,co,inj,surj⟩
  have a : Base p := ⟨base⟩
  checkWindow p a "cut1.cert"

theorem forbidden1 (m : Machine 16) (q : Q) : ¬ Consistent sample1 m q :=
  exclude separated1 deny1
end Windows
#print axioms Windows.forbidden1
