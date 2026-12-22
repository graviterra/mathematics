import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRouteScalarRigidity
import TetraStereo.Engine.RingRotorRefCyclesRoots

/-!
# A scalar orbit before its first turning point
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Scalar

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff





structure Quarter (f q v : ℝ → ℝ) (T a : ℝ) : Prop where
  time : 0 < T
  amp : 0 < a
  start : q 0 = 0
  turn : q T = a
  rest : v T = 0
  qcont : ContinuousOn q (Icc 0 T)
  vcont : ContinuousOn v (Icc 0 T)
  speed : ∀ t ∈ Ico 0 T, 0 < v t
  dq : ∀ t ∈ Ico 0 T, HasDerivAt q (v t) t
  dv : ∀ t ∈ Ico 0 T, HasDerivAt v (f (q t)) t

assert_kernel_only Quarter



end TetraStereo.Engine.RingSaddle.Passage.Scalar
end
