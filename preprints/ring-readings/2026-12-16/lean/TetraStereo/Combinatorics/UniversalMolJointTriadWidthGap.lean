import TetraStereo.Combinatorics.UniversalMolJointTriadWidthEdge

/-!
# An open gap in report space forced by measurement error

A reading with absolute error δ admits a common report precisely when
the two noiseless values differ by at most 2δ. To suppress any diagonal
ambiguity larger than r, the planar samples at opposite parameters s
and -s must differ by strictly more than 4δ whenever r < 2+s.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four
open Set

variable {f : Map4 → ℝ} {r s δ : ℝ}

def Noisy (f : Map4 → ℝ) (δ r : ℝ) :=
  ∀ p q, Realizes rows p → Realizes rows q → |f p - f q| ≤ 2*δ →
    |A p - A q| ≤ r ∧ |B p - B q| ≤ r

theorem common (a b : ℝ) :
    |a-b| ≤ 2*δ ↔ ∃ y : ℝ, |y-a| ≤ δ ∧ |y-b| ≤ δ := by
  simp only [abs_le]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨(a+b)/2,by constructor <;> linarith,by constructor <;> linarith⟩
  rintro ⟨y,⟨a,b⟩,c,d⟩
  constructor <;> linarith

theorem exact_of_noisy (h : Noisy f δ r) (pos : 0 ≤ δ) : Bounds f r := by
  intro p q hp hq eq
  apply h p q hp hq
  rw [eq,sub_self,abs_zero]
  positivity

theorem forced_gap (cont : ContinuousOn f (Realizes rows)) (h : Noisy f δ r)
    (pos : 0 ≤ δ) (lo : 0 < s) (hi : s < 2) (wide : r < 2+s) :
    4*δ < |f (edge s) - f (edge (-s))| := by
  obtain ⟨x,x0,x2,gap,mid⟩ := sandwich cont (exact_of_noisy h pos) lo hi wide
  obtain ⟨ok,a,b⟩ := sample_spec (show Feasible x x from ⟨x0,x0,by linarith⟩)
  obtain ⟨pl,ax,_⟩ := planar (by linarith : -2 < s) hi
  obtain ⟨mi,_,bx⟩ := planar (by linarith : -2 < -s) (by linarith)
  have u : 2*δ < |f (edge s) - f (sample x x)| := by
    by_contra! le
    have e := (abs_le.mp (h _ _ pl ok le).1).2
    linarith only [e,ax,a,gap]
  have v : 2*δ < |f (edge (-s)) - f (sample x x)| := by
    by_contra! le
    have e := (abs_le.mp (h _ _ mi ok le).2).2
    linarith only [e,bx,b,gap]
  rcases mem_uIcc.mp mid with ⟨l,t⟩|⟨l,t⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr l)] at u
    rw [abs_of_nonneg (sub_nonneg.mpr t)] at v
    linarith only [u,v,neg_le_abs (f (edge s) - f (edge (-s)))]
  rw [abs_of_nonpos (sub_nonpos.mpr l)] at v
  rw [abs_of_nonneg (sub_nonneg.mpr t)] at u
  linarith only [u,v,le_abs_self (f (edge s) - f (edge (-s)))]

assert_kernel_only common
assert_kernel_only exact_of_noisy
assert_kernel_only forced_gap

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four
