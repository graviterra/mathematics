import TetraStereo.Combinatorics.ShortDescentAvoid

/-!
# One direction for all detected sums on a fixed support

A single detector fixes a prime-field line for the last-coordinate
sums of all lists on that support whose base coordinates sum to zero.
Each list's own detector ensures its sum on this line is nonzero.
-/
namespace Zakharov.Transport.Ray
open Finset

def detects (p : ℕ) [Fact p.Prime] {K ι : Type} [Field K] [Algebra (ZMod p) K] {d : ℕ}
    (B : ι → Fin d → ZMod p) (x : ι → K) (f : Fin p → ι) : Prop :=
  ∃ a : K, a ≠ 0 ∧ ∃ c : K, ∃ v : Fin d → K, ∃ r : Fin p → ZMod p,
    (∀ i, algebraMap (ZMod p) K (r i) = c +
      (∑ j, v j * algebraMap (ZMod p) K (B (f i) j)) + a * x (f i)) ∧ ∑ i, r i ≠ 0

variable {ι : Type} {p d : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {B : ι → Fin d → ZMod p} {x : ι → K} {f : Fin p → ι}

theorem read_sum (hz : ∀ j, ∑ i, B (f i) j = 0)
    {a c : K} {v : Fin d → K} {r : Fin p → ZMod p}
    (hr : ∀ i, algebraMap (ZMod p) K (r i) = c +
      (∑ j, v j * algebraMap (ZMod p) K (B (f i) j)) + a * x (f i)) :
    algebraMap (ZMod p) K (∑ i, r i) = a * ∑ i, x (f i) := by
  have hp : (p : K) = 0 := by
    rw [← map_natCast (algebraMap (ZMod p) K),ZMod.natCast_self,map_zero]
  have tail (j) : ∑ i, algebraMap (ZMod p) K (B (f i) j) = 0 := by
    rw [← map_sum,hz,map_zero]
  rw [map_sum]
  simp only [hr,sum_add_distrib]
  rw [sum_comm (f := fun i j => v j * algebraMap (ZMod p) K (B (f i) j))]
  simp [← mul_sum,tail,nsmul_eq_mul,hp]

theorem detects.sum_ne (h : detects p B x f) (hz : ∀ j, ∑ i, B (f i) j = 0) :
    ∑ i, x (f i) ≠ 0 := by
  obtain ⟨a,_,c,v,r,hr,ne⟩ := h
  intro bad
  apply ne
  apply (algebraMap (ZMod p) K).injective
  rw [read_sum hz hr,bad,mul_zero,map_zero]

theorem guard [DecidableEq ι] (B : ι → Fin d → ZMod p) (x : ι → K) (S : Finset ι) :
    ∃ z : K, z ≠ 0 ∧ ∀ g : Fin p → ι, univ.image g = S →
      (∀ j, ∑ i, B (g i) j = 0) → detects p B x g →
      ∃ b : ZMod p, b ≠ 0 ∧ ∑ i, x (g i) = b • z := by
  by_cases possible : ∃ f : Fin p → ι, univ.image f = S ∧ detects p B x f
  · obtain ⟨f,hs,a,na,c,v,r,hr,_⟩ := possible
    refine ⟨a⁻¹,inv_ne_zero na,?_⟩
    intro g hg hz det
    have pre (i) : ∃ j, f j = g i := by
      have mem : g i ∈ univ.image f := by rw [hs,← hg]; exact mem_image_of_mem _ (mem_univ _)
      obtain ⟨j,_,hj⟩ := mem_image.mp mem
      exact ⟨j,hj⟩
    choose k hk using pre
    have read := read_sum (x:=x) (a:=a) (c:=c) (v:=v) (r:=r ∘ k) hz
      (fun i => by simpa only [Function.comp_apply,hk] using hr (k i))
    have eq : ∑ i, x (g i) = (∑ i, (r ∘ k) i) • a⁻¹ := by
      rw [Algebra.smul_def,read,mul_comm a,mul_inv_cancel_right₀ na]
    refine ⟨_,?_,eq⟩
    intro e
    rw [e,zero_smul] at eq
    exact det.sum_ne hz eq
  · exact ⟨1,one_ne_zero,fun g hg _ det => (possible ⟨g,hg,det⟩).elim⟩

assert_kernel_only read_sum
assert_kernel_only detects.sum_ne
assert_kernel_only guard
#print axioms Zakharov.Transport.Ray.guard
end Zakharov.Transport.Ray
