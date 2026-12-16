import TetraStereo.Combinatorics.ShortDescentApex
import TetraStereo.Combinatorics.ShortDescentQuadratic

/-!
# Projecting every silent sum

In the two-direction case a single determinant keeps the image of
the whole prime span injective. In the forced case one nonzero
scalar protects all lists of exactly this support. Both types of
conditions are imposed on the same prime-linear functional.
-/
namespace Zakharov.Transport.Plane

open Finset
variable {ι K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

def Aligned (B : ι → Fin 3 → ZMod p) (X : ι → Fin 2 → K)
    [DecidableEq ι] (U : Fin 2 → Fin 2 → K) : Prop :=
  wedge (U 0) (U 1) ≠ 0 ∧ ∀ u, Essential B X u →
    ∃ a : K, a ≠ 0 ∧ ∃ b : Fin 2 → ZMod p, ∀ j,
      u j = a * ∑ i, algebraMap (ZMod p) K (b i) * U i j

variable {B : ι → Fin 3 → ZMod p} {X : ι → Fin 2 → K} {U : Fin 2 → Fin 2 → K}

omit [Fact p.Prime] [Algebra (ZMod p) K] in
theorem frame_zero (hn : wedge (U 0) (U 1) ≠ 0) (v : Fin 2 → K)
    (h : ∀ i, pair (U i) v = 0) : v = 0 := by
  have a := h 0
  have b := h 1
  funext j
  apply (mul_eq_zero.mp (show wedge (U 0) (U 1) * v j = 0 from ?_)).resolve_left hn
  unfold wedge pair at *
  fin_cases j
  · change _ * v 0 = _
    linear_combination U 1 1 * a - U 0 1 * b
  · change _ * v 1 = _
    linear_combination U 0 0 * b - U 1 0 * a

theorem projected_pair (u : Fin 2 → K) (a : K) (na : a ≠ 0) (b : Fin 2 → ZMod p)
    (hu : ∀ j, u j = a * ∑ i, algebraMap (ZMod p) K (b i) * U i j)
    (φ : K →ₗ[ZMod p] ZMod p) (v : Fin 2 → K) (zero : ∀ j, φ (pair (U j) v) = 0) :
    φ (a⁻¹ * pair u v) = 0 := by
  have e : a⁻¹ * pair u v = ∑ j, b j • pair (U j) v := by
    simp only [pair,hu,Fin.sum_univ_two,Algebra.smul_def]
    field_simp
    ring
  simp [e,map_smul,zero]

variable [DecidableEq ι] [Fintype ι]

theorem guard (h : Readout p (point B X)) (ha : Aligned B X U) (S : Finset ι) :
    ∃ a : K, ∃ z w : Fin 2 → K, a ≠ 0 ∧ wedge z w ≠ 0 ∧
    ∀ φ : K →ₗ[ZMod p] ZMod p, φ a ≠ 0 → wedge (φ ∘ z) (φ ∘ w) ≠ 0 →
      ∀ f : Fin p → ι, univ.image f = S → Silent B f → (∃ i j, f i ≠ f j) →
      ¬ ∀ j, φ (pair (U j) (total X f)) = 0 := by
  have eye : wedge (![1,0] : Fin 2 → K) ![0,1] ≠ 0 := by simp [wedge]
  by_cases active : Active B S
  · rcases alternatives h active with ⟨u,v,hu,hv,hd⟩ | ⟨u,he,forced⟩
    · obtain ⟨z,w,det,hw⟩ := thin hu hv hd U ha.1
      refine ⟨1,z,w,one_ne_zero,det,fun φ _ good f hf hs mix bad => ?_⟩
      obtain ⟨a,b,e⟩ := hw f (fun i => hf ▸ mem_image_of_mem _ (mem_univ i)) hs
      have kill (j) : φ (z j) * a + φ (w j) * b = 0 := by
        have eq := bad j
        rw [e,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm a,mul_comm b] at eq
        exact eq
      have both : (![a,b] : Fin 2 → ZMod p) = 0 := by
        apply frame_zero (U:=fun j => ![φ (z j),φ (w j)])
        · simpa [wedge,mul_comm] using good
        · intro j
          simpa [pair] using kill j
      have ea : a = 0 := congrFun both 0
      have eb : b = 0 := congrFun both 1
      apply nonvanishing h f hs mix
      apply frame_zero ha.1
      exact fun j => by simp [e,ea,eb]
    · obtain ⟨a,na,b,hu⟩ := ha.2 u he
      refine ⟨a⁻¹,_,_,inv_ne_zero na,eye,fun φ good _ f hf hs mix bad => ?_⟩
      obtain ⟨r,nr,hr⟩ := forced.detects h he.1 f hf hs mix
      have kill := projected_pair u a na b hu φ _ bad
      rw [hr,mul_comm,← Algebra.smul_def,map_smul,smul_eq_mul] at kill
      exact mul_ne_zero nr good kill
  · exact ⟨1,_,_,one_ne_zero,eye,fun _ _ _ f hf hs mix => (active ⟨f,hf,hs,mix⟩).elim⟩

assert_kernel_only frame_zero
assert_kernel_only projected_pair
assert_kernel_only guard
end Zakharov.Transport.Plane
