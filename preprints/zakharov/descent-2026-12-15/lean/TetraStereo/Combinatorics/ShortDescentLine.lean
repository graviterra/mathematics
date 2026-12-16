import TetraStereo.Combinatorics.ShortDescentRay
import TetraStereo.Combinatorics.ShortTransportBase

/-!
# Descent with one coordinate outside the prime field

For each support, consider mixed lists of length p whose four prime
coordinates sum to zero. A detector for just one such list forces the
remaining sums of *all* such lists to lie on a single prime-field line.
Each sum is nonzero by the readout property. One linear functional can
avoid all of those lines at once, using at most one guard per support.
-/
namespace Zakharov.Transport
open EmptySimplexPacking Finset

variable {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]

namespace Line

def points (B : ι → Fin 4 → ZMod p) (x : ι → K) (i : ι) : Fin 5 → K :=
  Fin.cons (x i) (fun j => algebraMap (ZMod p) K (B i j))

theorem detects (B : ι → Fin 4 → ZMod p) (x : ι → K) (h : Readout p (points B x))
    (f : Fin p → ι) (mixed : ∃ i j, f i ≠ f j) (hz : ∀ j, ∑ i, B (f i) j = 0) :
    Ray.detects p B x f := by
  obtain ⟨r,⟨c,u,hr⟩,ne⟩ := h f mixed
  have eq (i) : algebraMap (ZMod p) K (r i) = c +
      (∑ j : Fin 4, u j.succ * algebraMap (ZMod p) K (B (f i) j)) + u 0 * x (f i) := by
    rw [hr,Fin.sum_univ_succ,add_assoc,add_comm (∑ j : Fin 4, _)]
    rfl
  refine ⟨u 0,?_,c,fun j => u j.succ,r,eq,ne⟩
  intro zero
  apply ne
  apply (algebraMap (ZMod p) K).injective
  rw [Ray.read_sum hz eq,zero,zero_mul,map_zero]

theorem guard [DecidableEq ι] (B : ι → Fin 4 → ZMod p) (x : ι → K)
    (h : Readout p (points B x)) (S : Finset ι) :
    ∃ z : K, z ≠ 0 ∧ ∀ g : Fin p → ι, univ.image g = S →
      (∃ i j, g i ≠ g j) → (∀ j, ∑ i, B (g i) j = 0) →
      ∃ b : ZMod p, b ≠ 0 ∧ ∑ i, x (g i) = b • z := by
  obtain ⟨z,nz,keep⟩ := Ray.guard B x S
  exact ⟨z,nz,fun g hg hm hz => keep g hg hz (detects B x h g hm hz)⟩

end Line

theorem line_descent [Fintype ι] (hp : 2 ^ Fintype.card ι < p)
    (B : ι → Fin 4 → ZMod p) (x : ι → K)
    (h : Readout p (fun i => Fin.cons (α:=fun _ : Fin 5 => K) (x i)
      (fun j => algebraMap (ZMod p) K (B i j)))) :
    ∃ φ : K →ₗ[ZMod p] ZMod p,
      Hollow p (fun i => Fin.cons (α:=fun _ : Fin 5 => ZMod p) (φ (x i)) (B i)) := by
  classical
  choose z nz line using Line.guard B x h
  have count : (univ.image z).card < p :=
    card_image_le.trans_lt (by simpa using hp)
  obtain ⟨φ,good⟩ := avoid_nonzero _ count (by
    rintro a ha
    obtain ⟨S,_,rfl⟩ := mem_image.mp ha
    exact nz S)
  refine ⟨φ,?_⟩
  intro g eq i j
  by_contra ne
  obtain ⟨b,hb,he⟩ := line _ g rfl ⟨i,j,ne⟩
    (fun l => by simpa [sum_apply] using congrFun eq l.succ)
  have zero : φ (∑ q, x (g q)) = 0 := by
    simpa [map_sum,sum_apply] using congrFun eq (0 : Fin 5)
  rw [he,map_smul,smul_eq_mul] at zero
  exact mul_ne_zero hb (good _ (mem_image_of_mem _ (mem_univ _))) zero

assert_kernel_only Line.detects
assert_kernel_only Line.guard
assert_kernel_only line_descent
#print axioms Zakharov.Transport.line_descent
end Zakharov.Transport
