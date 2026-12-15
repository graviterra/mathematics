import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import TetraStereo.Combinatorics.EmptySimplexUpperMoments

/-!
# Averaging on arbitrary finite message groups
The lower height hypothesis will imply injectivity. We never choose a basis of the group.
-/
namespace EmptySimplexRank
open Finset EmptySimplexUpper

variable {A B ι : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
variable {p : ℕ} [Fact p.Prime]

/-- The uniform distribution pushes to the uniform distribution under a surjection. -/
theorem uniform (f : A →+ B) (hf : Function.Surjective f) (g : B → ℤ) :
    (Fintype.card B : ℤ) * ∑ x, g (f x) =
    (Fintype.card A : ℤ) * ∑ y, g y := by
  calc
    _ = ∑ _y : B, ∑ x, g (f x) := by simp
    _ = ∑ y : B, ∑ x, g (y + f x) := by
      apply sum_congr rfl
      intro y _
      obtain ⟨a, rfl⟩ := hf y
      exact (Fintype.sum_equiv (Equiv.addLeft a) (fun x ↦ g (f a + f x))
        (fun x ↦ g (f x)) (by intro x; simp)).symm
    _ = ∑ _x : A, ∑ y, g y := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      exact Fintype.sum_equiv (Equiv.addRight (f x)) _ _ (fun _ ↦ rfl)
    _ = _ := by simp

/-- Kernel sizes with natural-number cardinality, no division. -/
theorem ker_size (f : A →+ ZMod p) (hf : Function.Surjective f) [Fintype f.ker] :
    p * Fintype.card f.ker = Fintype.card A := by
  have h := uniform f hf (fun b ↦ if b = 0 then 1 else 0)
  have hcard : Fintype.card f.ker = #{x : A | f x = 0} := by
    exact (show Fintype.card f.ker = Fintype.card {x // f x = 0} from
      Fintype.card_congr (Equiv.refl _)).trans (Fintype.card_subtype (fun x ↦ f x = 0))
  rw [hcard]
  have he : (p : ℤ) * (#{x : A | f x = 0} : ℕ) = Fintype.card A := by
    simpa [ZMod.card] using h
  exact Int.ofNat_inj.mp (by rw [Int.natCast_mul]; exact he)

omit [Fintype A] in
theorem onto (f : A →+ ZMod p) (hf : ∃ x, f x ≠ 0) : Function.Surjective f := by
  obtain ⟨x,hx⟩ := hf
  intro v
  refine ⟨(v / f x).val • x, ?_⟩
  rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, div_mul_cancel₀ _ hx]

omit [Fintype A] in
theorem independent (f g : A →+ ZMod p) (hf : Function.Surjective f)
    (h : ∃ x, f x = 0 ∧ g x ≠ 0) : Function.Surjective (f.prod g) := by
  obtain ⟨u,hu,hg⟩ := h
  rintro ⟨v,w⟩
  obtain ⟨x, hx⟩ := hf v
  let y := ((w - g x)/g u).val • u
  have he : g y = w - g x := by
    unfold y
    rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, div_mul_cancel₀ _ hg]
  have he' : f y = 0 := by simp [y, hu]
  refine ⟨y+x, ?_⟩
  apply Prod.ext
  · change f (y+x) = v
    rw [map_add, he', zero_add, hx]
  · change g (y+x) = w
    rw [map_add, he, sub_add_cancel]

theorem decorrelate (f g : A →+ ZMod p) (h : Function.Surjective (f.prod g)) :
    (∑ x, swing (f x) * swing (g x)) = 0 := by
  have prod_zero : (∑ z : ZMod p × ZMod p, swing z.1 * swing z.2) = 0 := by
    rw [Fintype.sum_prod_type, ← Fintype.sum_mul_sum, swing_mean, zero_mul]
  have ht := uniform (f.prod g) h (fun z ↦ swing z.1 * swing z.2)
  rw [prod_zero, mul_zero] at ht
  have hp : (Fintype.card (ZMod p × ZMod p) : ℤ) ≠ 0 :=
    by have := Fintype.card_pos (α := ZMod p × ZMod p); omega
  exact (mul_eq_zero.mp ht).resolve_left hp

theorem one_energy (f : A →+ ZMod p) (hf : Function.Surjective f) :
    3 * (∑ x, swing (f x) ^ 2) = (Fintype.card A : ℤ) * (p-1 : ℤ) * (p-2 : ℤ) := by
  have h := uniform f hf (fun y ↦ swing y ^ 2)
  rw [ZMod.card] at h
  have h0 : (p : ℤ) ≠ 0 := by have := (Fact.out : p.Prime).pos; omega
  apply mul_left_cancel₀ h0
  linarith [congrArg (fun z : ℤ ↦ (Fintype.card A : ℤ) * z) (swing_energy (p:=p))]

def net (S : Finset ι) (f : ι → A →+ ZMod p) (x : A) : ℤ := ∑ i ∈ S, swing (f i x)

theorem net_energy (S : Finset ι) (f : ι → A →+ ZMod p)
    (hf : ∀ i ∈ S, Function.Surjective (f i))
    (hind : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Function.Surjective ((f i).prod (f j))) :
    3 * (∑ x, net S f x ^ 2) =
      (S.card : ℤ) * Fintype.card A * (p-1 : ℤ) * (p-2 : ℤ) := by
  classical
  have diag : (∑ x, net S f x ^ 2) = ∑ i ∈ S, ∑ x, swing (f i x)^2 := by
    simp_rw [net, pow_two, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    simp_rw [mul_sum]
    rw [sum_comm, sum_eq_single i]
    · intro j hj hne
      exact decorrelate _ _ (hind i hi j hj hne.symm)
    · exact fun h ↦ (h hi).elim
  rw [diag, mul_sum]
  calc
    _ = ∑ _i ∈ S, ((Fintype.card A : ℤ) * (p-1 : ℤ) * (p-2 : ℤ)) :=
      sum_congr rfl fun i hi ↦ one_energy _ (hf i hi)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

assert_kernel_only net_energy
end EmptySimplexRank
