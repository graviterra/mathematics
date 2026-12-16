import TetraStereo.Combinatorics.UniversalGermDegreeBasic
import Mathlib.Topology.Algebra.Polynomial

/-! # Quartic sign information for real parameters

A test may use equality. The two weak signs of each rational polynomial
retain values attained only at an isolated irrational parameter.
-/
namespace TetraStereo.Combinatorics.Universal.Patch.Fiber

open Polynomial

def Controlled {α : Type} (f : ℝ → α) : Prop :=
  ∃ ps : List (Polynomial ℚ), (∀ p ∈ ps, p.natDegree ≤ 4) ∧
    ∀ x y : ℝ, (∀ p ∈ ps, (0 ≤ aeval x p ↔ 0 ≤ aeval y p) ∧
      (aeval x p ≤ 0 ↔ aeval y p ≤ 0)) → f x = f y

variable {α β γ : Type}

theorem Controlled.const (a : α) : Controlled (fun _ => a) :=
  ⟨[],by simp,fun _ _ _ => rfl⟩

theorem Controlled.map {f : ℝ → α} (hf : Controlled f) (g : α → β) :
    Controlled (fun x => g (f x)) := by
  obtain ⟨ps,d,h⟩ := hf
  exact ⟨ps,d,fun x y e => congrArg g (h x y e)⟩

theorem Controlled.binary {f : ℝ → α} {g : ℝ → β} (hf : Controlled f) (hg : Controlled g)
    (op : α → β → γ) : Controlled (fun x => op (f x) (g x)) := by
  obtain ⟨ps,d,h⟩ := hf
  obtain ⟨qs,e,k⟩ := hg
  refine ⟨ps ++ qs,List.forall_mem_append.mpr ⟨d,e⟩,fun x y a => ?_⟩
  rw [List.forall_mem_append] at a
  exact congrArg₂ op (h x y a.1) (k x y a.2)

theorem Controlled.exists_mem (xs : List α) (f : α → ℝ → Prop)
    (h : ∀ a, Controlled (f a)) : Controlled (fun x => ∃ a ∈ xs, f a x) := by
  induction xs with
  | nil => simpa using Controlled.const False
  | cons a xs ih =>
    simpa [or_and_right,exists_or] using (h a).binary ih Or

theorem Controlled.forall_mem (xs : List α) (f : α → ℝ → Prop)
    (h : ∀ a, Controlled (f a)) : Controlled (fun x => ∀ a ∈ xs, f a x) := by
  induction xs with
  | nil => simpa using Controlled.const True
  | cons a xs ih =>
    simpa only [List.forall_mem_cons] using (h a).binary ih And

def Affine (f : ℝ → ℝ) : Prop :=
  ∃ a b : ℚ, ∀ x : ℝ, f x = (a : ℝ) + (b : ℝ) * x

def Degree (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ p : Polynomial ℚ, p.natDegree ≤ n ∧ ∀ x, aeval x p = f x

namespace Degree
variable {n m : ℕ} {f g : ℝ → ℝ}

theorem weaken (hf : Degree n f) (h : n ≤ m) : Degree m f := by
  obtain ⟨p,d,e⟩ := hf
  exact ⟨p,d.trans h,e⟩

theorem const (a : ℚ) : Degree 0 (fun _ => (a : ℝ)) :=
  ⟨C a,by simp,fun _ => by simp⟩

theorem add (hf : Degree n f) (hg : Degree n g) : Degree n (fun x => f x + g x) := by
  obtain ⟨p,d,h⟩ := hf
  obtain ⟨q,e,k⟩ := hg
  exact ⟨p+q,natDegree_add_le_of_degree_le d e,fun x => by rw [map_add,h,k]⟩

theorem sub (hf : Degree n f) (hg : Degree n g) : Degree n (fun x => f x - g x) := by
  obtain ⟨p,d,h⟩ := hf
  obtain ⟨q,e,k⟩ := hg
  exact ⟨p-q,(natDegree_sub_le_of_le d e).trans (max_le le_rfl le_rfl),
    fun x => by rw [map_sub,h,k]⟩

theorem mul (hf : Degree n f) (hg : Degree m g) : Degree (n+m) (fun x => f x * g x) := by
  obtain ⟨p,d,h⟩ := hf
  obtain ⟨q,e,k⟩ := hg
  exact ⟨p*q,natDegree_mul_le_of_le d e,fun x => by rw [map_mul,h,k]⟩

theorem sq (hf : Degree n f) : Degree (2*n) (fun x => (f x)^2) := by
  obtain ⟨p,d,h⟩ := hf
  exact ⟨p^2,natDegree_pow_le_of_le 2 d,fun x => by rw [map_pow,h]⟩

theorem nonneg (hf : Degree n f) (h : n ≤ 4) : Controlled (fun x => 0 ≤ f x) := by
  obtain ⟨p,d,e⟩ := hf
  refine ⟨[p],by simpa using d.trans h,fun x y k => ?_⟩
  simpa only [e] using propext (k p (by simp)).1

end Degree

theorem Affine.degree {f : ℝ → ℝ} (hf : Affine f) : Degree 1 f := by
  obtain ⟨a,b,h⟩ := hf
  rw [funext h]
  exact ((Degree.const a).weaken (by decide : 0 ≤ 1)).add
    ((Degree.const b).mul (show Degree 1 (fun x => x) from ⟨X,by simp,fun _ => aeval_X _⟩))

theorem Affine.nonneg {f : ℝ → ℝ} (hf : Affine f) : Controlled (fun x => 0 ≤ f x) :=
  hf.degree.nonneg (by decide)

assert_kernel_only Controlled.const
assert_kernel_only Controlled.map
assert_kernel_only Controlled.binary
assert_kernel_only Controlled.exists_mem
assert_kernel_only Controlled.forall_mem
assert_kernel_only Affine.degree
assert_kernel_only Affine.nonneg
end TetraStereo.Combinatorics.Universal.Patch.Fiber
