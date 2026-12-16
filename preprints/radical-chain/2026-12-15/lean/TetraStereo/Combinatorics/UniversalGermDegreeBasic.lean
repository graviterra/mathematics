import TetraStereo.Combinatorics.UniversalGermTrial

/-! # Functions controlled by finitely many quartic signs over the rationals

The controlling list can be empty. Two inputs must give the same answer
if every sign in the list agrees, including exact zero. No connectedness
assumption is needed on the region with a given sign pattern.
-/
namespace TetraStereo.Combinatorics.Universal.Patch.Germ
open Polynomial

def Quartic {α : Type} (f : ℚ → α) : Prop :=
  ∃ ps : List (Polynomial ℚ), (∀ p ∈ ps, p.natDegree ≤ 4) ∧
    ∀ x y, (∀ p ∈ ps, Sign.rat (p.eval x) = Sign.rat (p.eval y)) → f x = f y

variable {α β γ : Type}

theorem Quartic.const (a : α) : Quartic (fun _ => a) :=
  ⟨[],by simp,fun _ _ _ => rfl⟩

theorem Quartic.map {f : ℚ → α} (hf : Quartic f) (g : α → β) :
    Quartic (fun x => g (f x)) := by
  obtain ⟨ps,d,h⟩ := hf
  exact ⟨ps,d,fun x y e => congrArg g (h x y e)⟩

theorem Quartic.binary {f : ℚ → α} {g : ℚ → β} (hf : Quartic f) (hg : Quartic g)
    (op : α → β → γ) : Quartic (fun x => op (f x) (g x)) := by
  obtain ⟨ps,d,h⟩ := hf
  obtain ⟨qs,e,k⟩ := hg
  refine ⟨ps ++ qs,List.forall_mem_append.mpr ⟨d,e⟩,fun x y a => ?_⟩
  rw [List.forall_mem_append] at a
  exact congrArg₂ op (h x y a.1) (k x y a.2)

theorem Quartic.all (xs : List α) (f : α → ℚ → Bool) (h : ∀ a, Quartic (f a)) :
    Quartic (fun x => xs.all (fun a => f a x)) := by
  induction xs with
  | nil => exact Quartic.const true
  | cons a xs ih =>
    simp only [List.all_cons]
    exact (h a).binary ih (· && ·)

theorem Quartic.any (xs : List α) (f : α → ℚ → Bool) (h : ∀ a, Quartic (f a)) :
    Quartic (fun x => xs.any (fun a => f a x)) := by
  induction xs with
  | nil => exact Quartic.const false
  | cons a xs ih =>
    simp only [List.any_cons]
    exact (h a).binary ih (· || ·)

def PolyDeg (n : ℕ) (f : ℚ → ℚ) : Prop :=
  ∃ p : Polynomial ℚ, p.natDegree ≤ n ∧ ∀ x, p.eval x = f x

namespace PolyDeg
variable {n m : ℕ} {f g : ℚ → ℚ}

theorem weaken (hf : PolyDeg n f) (h : n ≤ m) : PolyDeg m f := by
  obtain ⟨p,d,e⟩ := hf
  exact ⟨p,d.trans h,e⟩

theorem sign (hf : PolyDeg n f) (h : n ≤ 4) : Quartic (fun x => Sign.rat (f x)) := by
  obtain ⟨p,d,e⟩ := hf
  refine ⟨[p],by simpa using d.trans h,fun x y k => ?_⟩
  simpa only [e] using k p (by simp)

theorem const (a : ℚ) : PolyDeg 0 (fun _ => a) :=
  ⟨C a,by simp,fun _ => eval_C⟩

theorem add (hf : PolyDeg n f) (hg : PolyDeg n g) : PolyDeg n (fun x => f x + g x) := by
  obtain ⟨p,d,h⟩ := hf
  obtain ⟨q,e,k⟩ := hg
  exact ⟨p+q,natDegree_add_le_of_degree_le d e,fun x => by rw [eval_add,h,k]⟩

theorem sub (hf : PolyDeg n f) (hg : PolyDeg n g) : PolyDeg n (fun x => f x - g x) := by
  obtain ⟨p,d,h⟩ := hf
  obtain ⟨q,e,k⟩ := hg
  exact ⟨p-q,(natDegree_sub_le_of_le d e).trans (max_le le_rfl le_rfl),
    fun x => by rw [eval_sub,h,k]⟩

theorem mul (hf : PolyDeg n f) (hg : PolyDeg m g) : PolyDeg (n+m) (fun x => f x * g x) := by
  obtain ⟨p,d,h⟩ := hf
  obtain ⟨q,e,k⟩ := hg
  exact ⟨p*q,natDegree_mul_le_of_le d e,fun x => by rw [eval_mul,h,k]⟩

theorem sq (hf : PolyDeg n f) : PolyDeg (2*n) (fun x => (f x)^2) := by
  obtain ⟨p,d,h⟩ := hf
  exact ⟨p^2,natDegree_pow_le_of_le 2 d,fun x => by rw [eval_pow,h]⟩

theorem affine (a b : ℚ) : PolyDeg 1 (fun x => a + b*x) :=
  ((const a).weaken (by decide : 0 ≤ 1)).add
    ((const b).mul (show PolyDeg 1 (fun x => x) from ⟨X,by simp,fun _ => eval_X⟩))

end PolyDeg
assert_kernel_only Quartic.const
assert_kernel_only Quartic.map
assert_kernel_only Quartic.binary
assert_kernel_only Quartic.all
assert_kernel_only Quartic.any
assert_kernel_only PolyDeg.weaken
assert_kernel_only PolyDeg.sign
assert_kernel_only PolyDeg.const
assert_kernel_only PolyDeg.add
assert_kernel_only PolyDeg.sub
assert_kernel_only PolyDeg.mul
assert_kernel_only PolyDeg.sq
assert_kernel_only PolyDeg.affine
end TetraStereo.Combinatorics.Universal.Patch.Germ
