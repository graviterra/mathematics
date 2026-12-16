import TetraStereo.Combinatorics.ShortLastSix
import TetraStereo.Combinatorics.ShortKernelGlue

/-!
# Restricting the five coordinates and reading back a local affine function

A parameter on a three-site line takes values −1, 0, 1. The transverse
coordinates are the same on every line. The two endpoint intercepts
therefore add to twice the middle intercept.
-/
namespace Zakharov.Last
open ShortDimension
variable {p : ℕ} [Fact p.Prime] (C : ChartLift p 48)
    (a m z : Ten.Point) (f : Fin 9 ↪ Fin 48) (W : Fin 9 → Fin 3 → ZMod p)

def chartX (C : ChartLift p 48) (i : Fin 48) : Fin 5 → ZMod p :=
  Fin.append (C.Z i) (fun j => (C.Y i j : ZMod p))

theorem coordinates
    (param : ∀ k j, C.Y (f k) j = m j + (z j - m j) *
      ((if C.Y (f k) = z then 1 else 0) - (if C.Y (f k) = a then 1 else 0)))
    (hw : ∀ k, W k = Fin.cons (((if C.Y (f k) = z then 1 else 0) -
      (if C.Y (f k) = a then 1 else 0) : ℤ) : ZMod p) (C.Z (f k)))
    (j : Fin (2+3)) : (fun k => chartX C (f k) j) ∈ LinearMap.range (ev W) := by
  cases j using Fin.addCases with
  | left j =>
    refine ⟨(0,fun t => if j.succ = t then 1 else 0),?_⟩
    funext k
    simp [ev, chartX, hw k]
  | right j =>
    refine ⟨((m j : ZMod p),fun t => if 0 = t then ((z j - m j : ℤ) : ZMod p) else 0),?_⟩
    funext k
    simp only [ev,LinearMap.coe_mk,AddHom.coe_mk,chartX,Fin.append_right,param k j]
    simp [hw k]

theorem intercepts (ne : a ≠ m ∧ a ≠ z ∧ m ≠ z)
    (cov : ∀ i, C.Y i = a ∨ C.Y i = m ∨ C.Y i = z → ∃ k, f k = i)
    (hw : ∀ k, W k = Fin.cons (((if C.Y (f k) = z then 1 else 0) -
      (if C.Y (f k) = a then 1 else 0) : ℤ) : ZMod p) (C.Z (f k)))
    (v : Fin 48 → ZMod p) (hv : v ∘ f ∈ LinearMap.range (ev W)) :
    ∃ r s t : ZMod p, ∃ u : Fin 2 → ZMod p,
      (∀ i, C.Y i = a → v i = r + ∑ j, u j * C.Z i j) ∧
      (∀ i, C.Y i = m → v i = s + ∑ j, u j * C.Z i j) ∧
      (∀ i, C.Y i = z → v i = t + ∑ j, u j * C.Z i j) ∧ r + t = 2 * s := by
  obtain ⟨⟨c,w⟩,he⟩ := hv
  have val (i : Fin 48) (hi : C.Y i = a ∨ C.Y i = m ∨ C.Y i = z) :
      v i = c + (w 0 * (((if C.Y i = z then 1 else 0) -
        (if C.Y i = a then 1 else 0) : ℤ) : ZMod p) +
          ∑ j : Fin 2, w j.succ * C.Z i j) := by
    obtain ⟨k,rfl⟩ := cov i hi
    have e := congrFun he k
    change c + ∑ j, w j * W k j = v (f k) at e
    rw [← e, Fin.sum_univ_succ, hw k]
    simp
  refine ⟨c - w 0,c,c + w 0,fun j => w j.succ,?_,?_,?_,?_⟩
  · intro i h
    rw [val i (.inl h)]
    simp [h,ne.2.1,sub_eq_add_neg,add_assoc]
  · intro i h
    rw [val i (.inr (.inl h))]
    simp [h,ne.1.symm,ne.2.2]
  · intro i h
    rw [val i (.inr (.inr h))]
    simp [h,ne.2.1.symm,add_assoc]
  · ring

assert_kernel_only coordinates
assert_kernel_only intercepts
end Zakharov.Last
