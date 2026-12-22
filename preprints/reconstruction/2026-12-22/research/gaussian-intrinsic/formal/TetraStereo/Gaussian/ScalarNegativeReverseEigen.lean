import TetraStereo.Gaussian.ScalarNegativeEigen
import TetraStereo.Gaussian.ScalarNegativeShort

/-!
# Graviterra — the same three components on the opposite diagram

On the other side of a perfect pairing the two nonzero components
land in the annihilators of the original gates. Each has rank one
fifth. Allowing the whole space for the remaining component now gives
a uniform history cost of seven fifths.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle.Fork

open Set Function Hat Shear ScalarTerms ScalarTable ScalarIteration ScalarIteration.Negative

variable {G : Type} [AddCommGroup G]

theorem mirror_power {L : Type} [AddCommGroup L] {b : L →+ L →+ G}
    {A B : L →+ L} (h : Adjoint b A B) (x y : L) (n : ℕ) :
    b (A^[n] x) y = b x (B^[n] y) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',h _ _,ih,iterate_succ_apply]

variable (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)
local notation "W" => V Five u hu
local notation "S" => model Five u hu
local notation "X" => candidate u hu
local notation "M" => mask (I := Five) u hu

theorem mask_support {b : W →+ W →+ G} {i : Five} {Z : W →+ W}
    (h : Adjoint b (M {i}) Z) (y : W) :
    (fun _ => Z y) ∈ perp b (gate u hu i) := by
  intro v hv
  rw [Fintype.sum_unique,← h _ _,mask_kernel u hu i hv,_root_.map_zero]
  rfl

theorem mask_left {b : W →+ W →+ G} (hb : Perfect b) (i : Five) :
    rank (perp b (gate u hu i)) = 1/5 := by
  have a := hb.balance (gate_has u hu (broadcast_graph u hu i))
  rw [Fintype.card_unit,Nat.cast_one,gate_size] at a
  linarith only [a]

variable [Module ℚ (V Five u hu)]

theorem dual_powers {b : W →+ W →+ G} {Y A C : W →+ W} (hb : Perfect b)
    (h : Adjoint b X Y) (a : Adjoint b (M {0}) A) (c : Adjoint b (M {1}) C)
    (y : W) (n : ℕ) :
    Y^[n+1] y = A y + (2:ℚ)^(n+1) • C y := by
  apply determined hb
  intro x
  rw [← mirror_power h,powers,_root_.map_add,AddMonoidHom.add_apply,rat b,
    a _ _,c _ _,map_rat_smul,_root_.map_add]

theorem reversed_line (q : ℝ) (hq : 1 ≤ q) :
    q - 7/5 ≤ rowCurve (tests u hu).completed X q := by
  let b := Grid.universal S
  have hb : Perfect b := Grid.universal_perfect S
  have hc : Perfect b.flip := Grid.universal_reverse S
  let E := opposite (tests u hu).inside hb hc (tests u hu).linear
  have he : InAmbient (ambient S) E := ScalarIteration.Negative.inside (tests u hu).inside
    hb hc (tests u hu).linear
  have ce : ScalarGenerated.Closed (ambient S) E := ScalarIteration.Negative.closed
    (tests u hu).inside hb hc (tests u hu).linear (tests u hu).closed
  have le : WithLinear E ℚ := ScalarIteration.Negative.linear (tests u hu).inside
    hb hc (tests u hu).linear
  have f : Reflect b (tests u hu).completed E := forward (tests u hu).inside hb hc (tests u hu).linear
  obtain ⟨Y,hy,h⟩ := adjoint hb (candidate_graph u hu)
  obtain ⟨A,_,a⟩ := adjoint hb (mask_graph u hu ({0} : Finset Five))
  obtain ⟨C,_,c⟩ := adjoint hb (mask_graph u hu ({1} : Finset Five))
  have k : Preserves E Y := ScalarIteration.Negative.preserve he hb hc
    (backward (tests u hu).inside hb hc (tests u hu).linear) h (candidate_keeps u hu)
  have e : (7:ℝ)/5 = rank (univ : Set (Unit → W)) + rank (perp b (gate u hu 0)) +
      rank (perp b (gate u hu 1)) := by
    have r : rank (univ : Set (Unit → W)) = (Fintype.card Unit : ℝ) := (ranks S).whole
    rw [r,mask_left u hu hb,mask_left u hu hb]
    norm_num
  rw [row_eq_opposite (tests u hu).inside (tests u hu).closed (tests u hu).linear
    (candidate_graph u hu) (candidate_keeps u hu) hb hc hy h,e]
  refine expansion_line he ce k le E.full (f (old_gate u hu (.inl rfl)))
    (f (old_gate u hu (.inr rfl))) ?_ hq
  intro y
  refine ⟨y - A y - C y,_,_,mem_univ _,mask_support u hu a y,mask_support u hu c y,?_⟩
  intro n
  cases n with
  | zero => simp; abel
  | succ n => rw [dual_powers u hu hb h a c,if_neg (Nat.succ_ne_zero _),zero_add]

#print axioms mirror_power
#print axioms mask_support
#print axioms mask_left
#print axioms dual_powers
#print axioms reversed_line

end Graviterra.Gaussian.Cycle.Fork
end
