import TetraStereo.Combinatorics.GeoClassLift
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Simultaneous specialization of matrix conditions on finitely many patches

The rows x may be shared by all patches. On patch g fix an integral matrix N,
a prescribed term B and a target frame R. At a modular solution require

  B + N x = A R

for some invertible patch matrix A, with all equalities local to that patch.
Zero padding is allowed in the frames. One common scalar clears the B terms.
-/
namespace Zakharov.Specialize
open Finset Filter
open scoped Classical

variable {ι η κ γ : Type} [Fintype ι] [Fintype η] [Fintype κ] [Fintype γ]

structure Plan (ι η κ γ : Type) where
  region : γ → ι → Prop
  N : γ → κ → η → ℤ
  B : γ → κ → ι → ℤ
  R : γ → κ → ι → ℤ

namespace Plan
variable (P : Plan ι η κ γ)

def Modular (p : ℕ) :=
  ∃ (x : η → ι → ZMod p) (A : γ → Matrix κ κ (ZMod p)),
    (∀ g, (A g).det ≠ 0) ∧ ∀ g a i, P.region g i →
      (P.B g a i : ZMod p) + ∑ t, (P.N g a t : ZMod p) * x t i =
        ∑ b, A g a b * (P.R g b i : ZMod p)

def Solved (c : ℤ) (x : η → ι → ℤ) (A : γ → Matrix κ κ ℤ) :=
  c ≠ 0 ∧ (∀ g, (A g).det ≠ 0) ∧ ∀ g a i, P.region g i →
    c * P.B g a i + ∑ t, P.N g a t * x t i = ∑ b, A g a b * P.R g b i

private abbrev Slot (ι η κ γ : Type) := Option ((η × ι) ⊕ ((γ × κ) × κ))

private noncomputable def equation (h : (γ × κ) × ι) (s : Slot ι η κ γ) : ℤ :=
  if P.region h.1.1 h.2 then match s with
    | none => P.B h.1.1 h.1.2 h.2
    | some (.inl (t,i)) => if i = h.2 then P.N h.1.1 h.1.2 t else 0
    | some (.inr (w,b)) => if w = h.1 then -P.R h.1.1 b h.2 else 0
  else 0

private noncomputable def linear {K : Type} [CommRing K] (v : Slot ι η κ γ → K) (h : (γ × κ) × ι) :=
  ∑ s, (P.equation h s : K) * v s

private theorem form {K : Type} [CommRing K] (v : Slot ι η κ γ → K) (g : γ) (a : κ)
    (i : ι) (hi : P.region g i) :
    P.linear v ((g,a),i) = 0 ↔
    v none * (P.B g a i : K) + (∑ t, (P.N g a t : K) * v (some (.inl (t,i)))) =
      ∑ b, v (some (.inr ((g,a),b))) * (P.R g b i : K) := by
  unfold linear
  rw [Fintype.sum_option,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp [equation,hi,Finset.sum_ite_irrel,mul_comm]
  rw [← sub_eq_add_neg, ← add_sub_assoc, sub_eq_zero]

omit [Fintype ι] [Fintype η] [Fintype γ] in
private theorem det_preserved {p : ℕ} [Fact p.Prime] {A : Matrix κ κ (ZMod p)}
    {B : Matrix κ κ ℤ} {k : ZMod p} (hk : k ≠ 0)
    (hA : A.det ≠ 0) (he : ∀ a b, (B a b : ZMod p) = k * A a b) : B.det ≠ 0 := by
  have h : (Int.castRingHom (ZMod p)).mapMatrix B = k • A := by
    ext a b
    exact he a b
  have d := congrArg Matrix.det h
  rw [← RingHom.map_det, Matrix.det_smul] at d
  intro hz
  rw [hz,map_zero] at d
  exact mul_ne_zero (pow_ne_zero _ hk) hA d.symm

theorem specialize (h : ∀ L : ℕ, ∃ p : ℕ, L < p ∧ p.Prime ∧ P.Modular p) :
    ∃ (c : ℤ) (x : η → ι → ℤ) (A : γ → Matrix κ κ ℤ), P.Solved c x A := by
  let L := (1 + ∑ a, ∑ s, (P.equation a s).natAbs)^Fintype.card (Slot ι η κ γ)
  obtain ⟨p,big,pr,x,A,ht,he⟩ := h L
  letI : Fact p.Prime := ⟨pr⟩
  let v : Slot ι η κ γ → ZMod p := fun s =>
    s.elim 1 (Sum.elim (fun t => x t.1 t.2) (fun t => A t.1.1 t.1.2 t.2))
  have hr (t : (γ × κ) × ι) : P.linear v t = 0 := by
    rcases t with ⟨⟨g,a⟩,i⟩
    by_cases hi : P.region g i
    · rw [P.form v g a i hi]
      simpa [v] using he g a i hi
    · simp [linear,equation,hi]
  obtain ⟨k,w,hk,hw,hf⟩ := lift P.equation v big hr
  let y (t : η) (i : ι) := w (some (.inl (t,i)))
  let C (g : γ) : Matrix κ κ ℤ := Matrix.of fun a b => w (some (.inr ((g,a),b)))
  refine ⟨w none,y,C,?_,fun g => det_preserved hk (ht g) (fun a b => hw _),?_⟩
  · intro hz
    have e := hw none
    simp [v,hz] at e
    exact hk e.symm
  · intro g a i hi
    have hrow : P.linear w ((g,a),i) = 0 := by simpa [linear] using hf ((g,a),i)
    simpa [y,C] using (P.form w g a i hi).mp hrow

assert_kernel_only specialize
end Plan
end Zakharov.Specialize
