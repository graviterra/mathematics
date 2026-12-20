import TetraStereo.Combinatorics.LossGridCode

/-! # On retained words each binary threshold tests precisely the original threshold -/
namespace Graviterra.LossGrid
open CubeAdapt Fintype
open scoped Classical
noncomputable section
open Radix FrameRoute Filter Topology
variable {A : Type} [Fintype A] {P : ℝ → Setoid A}
namespace Code
variable (B : Code P) (c : Clock) (k : ℕ)

lemma saved_digit {x : c.Words A k} (hx : x ∈ (B.view c).good k) (i : Fin B.m) :
    c.split B.digits k (B.e ∘ x) i ∈ c.saved (B.digits i) k := by
  let f := Equiv.arrowCongr (Equiv.refl (Fin (c.n k))) B.e
  have e : B.e ∘ x ∈ (c.product B.digits).good k := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    change f (f.symm y) ∈ _
    rwa [Equiv.apply_symm_apply]
  have r : c.split B.digits k (B.e ∘ x) ∈ piFinset (fun i => c.saved (B.digits i) k) :=
    Finset.mem_map_equiv.mp e
  exact mem_piFinset.mp r i

lemma same_digit {x y : c.Words A k} (hx : x ∈ (B.view c).good k)
    (hy : y ∈ (B.view c).good k) (i : Fin B.m) :
    ((B.view c).encode k x : c.Blocks B.digits k) i =
      ((B.view c).encode k y : c.Blocks B.digits k) i ↔
      ∀ j, B.e (x j) i = B.e (y j) i := by
  constructor
  · exact fun e j => congrFun (c.sends (B.digits i) k (B.saved_digit c k hx i)
      (B.saved_digit c k hy i) e) j
  exact fun e => congrArg (c.send (B.digits i) k) (funext e)

lemma decode (s : ℝ) {x y : c.Words A k} (hx : x ∈ (B.view c).good k)
    (hy : y ∈ (B.view c).good k) (a : x ∈ c.saved A k) (b : y ∈ c.saved A k) :
    (B.lift c k s).r (c.send A k x) (c.send A k y) ↔
      ∀ j, (P (s * Real.sqrt (c.n k))).r (x j) (y j) := by
  have code (w : c.Words A k) (p : w ∈ (B.view c).good k) (q : w ∈ c.saved A k) :
      (B.chart c k) (c.send A k w) =
        flatten (B.bits c k) (B.budget c k) ((B.view c).encode k w) := by
    have l : (B.view c).link k ((B.view c).encode k w) = c.send A k w :=
      ((B.view c).alignment k).choose_spec w p q
    rw [← l,chart,Equiv.trans_apply,Equiv.symm_apply_apply]
    rfl
  change (∀ j, s ≤ B.scores c k j →
    B.chart c k (c.send A k x) j = B.chart c k (c.send A k y) j) ↔ _
  rw [code x hx a,code y hy b,scores,visible]
  have r : 0 < Real.sqrt (c.n k) := Real.sqrt_pos.mpr (FrameRoute.positive c k)
  constructor
  · intro e j
    apply (B.reads _ _ _).mpr
    intro i hi
    exact (B.same_digit c k hx hy i).mp (e i ((le_div_iff₀ r).mpr hi)) j
  intro e i hi
  apply (B.same_digit c k hx hy i).mpr
  exact fun j => (B.reads _ _ _).mp (e j) i ((le_div_iff₀ r).mp hi)

#print axioms saved_digit
#print axioms same_digit
#print axioms decode
end Code
end
end Graviterra.LossGrid
