import TetraStereo.Combinatorics.UniversalMolSpatialRoute

/-! # Reading chart labels from locally supported hand requests

A path consumes the difference of its endpoint orientations. Closing
every occurrence transports this fact to the global pose, even when
the four atom owners are all different. A strict hand supported on one
chart then fixes its Boolean label by a rational determinant. A zero
determinant instead makes that hand impossible.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Hinge.Net
open HexagonStrip Five

variable {I B J : Type} (N : Net I B J)

theorem walk_parity (s : B → Bool) {a b : B} {js : List J} (path : N.Walk a js b) :
    parity N.port (N.branch s) js = (s a ^^ s b) := by
  induction js generalizing a with
  | nil => rw [show a = b from path]; simp [parity]
  | cons j js ih =>
    obtain ⟨rfl,tail⟩ := path
    change ((N.port j).flip (N.branch s j) ^^ parity N.port (N.branch s) js) = _
    rw [ih tail]
    simp [branch,Port.flip]

def chartVol (b : B) (o x y z : I) : ℚ :=
  let u := N.chart b x - N.chart b o
  let v := N.chart b y - N.chart b o
  let w := N.chart b z - N.chart b o
  u 0 * (v 1 * w 2 - v 2 * w 1) + u 1 * (v 2 * w 0 - v 0 * w 2) +
  u 2 * (v 0 * w 1 - v 1 * w 0)

theorem chartVol_cast (b : B) (o x y z : I) :
    (N.chartVol b o x y z : ℝ) = volumeAt o (N.point b) x y z := by
  simp [chartVol,volumeAt,point,xyz,det]

variable {s : B → Bool} {t : J → ℝ} {cs : List (Constraint I)}

theorem pose_volume (ok : N.Well) (closed : N.Closed (N.branch s) t)
    (b : B) (o x y z : I)
    (ho : N.atSite b o) (hx : N.atSite b x) (hy : N.atSite b y) (hz : N.atSite b z) :
    volumeAt o (N.pose s t) x y z =
      if s b then -(N.chartVol b o x y z : ℝ) else (N.chartVol b o x y z : ℝ) := by
  have worldVol : volumeAt o (N.world (N.branch s) t) x y z =
      if s N.root ^^ s b then -volumeAt o (N.point b) x y z
      else volumeAt o (N.point b) x y z := by
    rw [volumeAt,← closed b _ hx,← closed b _ hy,← closed b _ hz,← closed b _ ho,
      ← N.walk_parity s (ok.path b)]
    exact chain_det N.port (N.branch s) t (N.route b) (fun j _ => ok.ready j)
      (N.point b o) (N.point b x) (N.point b y) (N.point b z)
  rw [pose,chartVol_cast]
  cases h : s N.root <;> cases g : s b <;>
    simp [Atlas.volume_neg,worldVol,h,g]

def handBit (b : B) (o x y z : I) : Sense → Bool
  | .positive => decide (N.chartVol b o x y z < 0)
  | .negative => decide (0 < N.chartVol b o x y z)

theorem pose_hand_iff (ok : N.Well) (closed : N.Closed (N.branch s) t)
    (b : B) (o x y z : I) (sense : Sense)
    (ho : N.atSite b o) (hx : N.atSite b x) (hy : N.atSite b y) (hz : N.atSite b z) :
    (Constraint.hand o x y z sense).Holds (N.pose s t) ↔
    N.chartVol b o x y z ≠ 0 ∧ s b = N.handBit b o x y z sense := by
  change sense.accepts (volumeAt o (N.pose s t) x y z) ↔ _
  rw [N.pose_volume ok closed b o x y z ho hx hy hz]
  cases sense <;> cases s b <;> simp [Sense.accepts,handBit] <;> grind

theorem accept_hand (ok : N.Well) (h : N.Accept cs s t)
    (b : B) (o x y z : I) (sense : Sense)
    (ho : N.atSite b o) (hx : N.atSite b x) (hy : N.atSite b y) (hz : N.atSite b z)
    (hand : .hand o x y z sense ∈ cs) :
    N.chartVol b o x y z ≠ 0 ∧ s b = N.handBit b o x y z sense :=
  (N.pose_hand_iff ok h.2.1 b o x y z sense ho hx hy hz).mp (h.2.2.2 _ hand)

assert_kernel_only walk_parity
assert_kernel_only chartVol_cast
assert_kernel_only pose_volume
assert_kernel_only pose_hand_iff
assert_kernel_only accept_hand
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Hinge.Net
