import TetraStereo.Combinatorics.UniversalMolLensTransport
import TetraStereo.Combinatorics.UniversalMolLensConjugateField

/-!
# The unaltered positive pivots suffice in any dimension

Gram rank transfers by equations. Positivity need only be checked on
one sequence of pivots in the field fixed by the embedding.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens

open HexagonStrip

namespace Transport
noncomputable section

variable {I : Type} {E : Subfield ℝ} (σ : E →+* ℝ)

variable {K : Subfield ℝ} {D F : I → I → ℝ} {σ} {x y : ℝ}

theorem Moves.fixed (h : Moves σ x y) (over : Over K σ) (m : x ∈ K) : y = x := by
  obtain ⟨a,rfl,rfl⟩ := h
  exact over a m

def Based (K : Subfield ℝ) : (I → I → ℝ) → ℕ → Prop
  | _,0 => True
  | G,n+1 => ∃ i, 0 < G i i ∧ G i i ∈ K ∧ Based K (peel G i) n

theorem Maps.rank (h : Maps σ D F) (over : Over K σ) (n : ℕ) (basis : Based K D n) :
    RankOK D n ↔ RankOK F n := by
  induction n generalizing D F with
  | zero =>
    exact ⟨fun z i j => (h i j).zero.mp (z i j),fun z i j => (h i j).zero.mpr (z i j)⟩
  | succ n ih =>
    obtain ⟨i,hi,ki,rest⟩ := basis
    have pi : 0 < F i i := ((h i i).fixed over ki).symm ▸ hi
    rw [pivot_iff i hi,pivot_iff i pi]
    exact ih (h.next i) rest

def Frame (K : Subfield ℝ) (D : I → I → ℝ) (n : ℕ) := ∃ a, Based K (gramAt D a) n

def Metric (D : I → I → ℝ) (n : ℕ) :=
  ∃ p : I → EuclideanSpace ℝ (Fin n), Function.Injective p ∧ ∀ i j, D i j = ‖p i-p j‖^2

theorem Maps.spatial (h : Maps σ D F) (over : Over K σ) (n : ℕ)
    (basis : Frame K D n) (ok : Metric D n) : Metric F n := by
  obtain ⟨p,inj,e⟩ := ok
  obtain ⟨a,b⟩ := basis
  obtain ⟨z,r⟩ := (distance_iff D a n).mpr ⟨p,e⟩
  obtain ⟨q,f⟩ := (distance_iff F a n).mp
    ⟨fun i => (h i i).zero.mp (z i),((h.gram a).rank over n b).mp r⟩
  refine ⟨q,fun i j eq => inj ?_,f⟩
  have zero := (h i j).zero.mpr (by rw [f,eq,sub_self,norm_zero]; norm_num)
  rw [e,sq_eq_zero_iff,norm_eq_zero,sub_eq_zero] at zero
  exact zero

assert_kernel_only Moves.fixed
assert_kernel_only Maps.rank
assert_kernel_only Maps.spatial
end
end Transport
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens

