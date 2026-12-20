import TetraStereo.Combinatorics.SwitchingSeparation
import TetraStereo.Combinatorics.SwitchingFix
import TetraStereo.Combinatorics.OneSplit
import TetraStereo.Combinatorics.FairBridgeSharp

/-! # The selector comparison holds on every selected table

No equal-block diagram, separation estimate, continuity, or modulus is
an input. The context-dependent swap fixes both refinements. The two
translated centers thus lie in the intersection of two small balls.
-/
namespace Graviterra.Switching
open GridMetric RankForcing RankForcing.Table SignedSelection Replication BorrowedBit
noncomputable section
variable {ι : Type} [DecidableEq ι] {n : ℕ}
  {S : Rules} (h : Output S) (u : ι ↪ ℕ)
local notation "G" => realized S
local notation "J" => Bits (Fin n)
local notation "α" => Equiv.Perm (Bits ι)
open scoped Classical
namespace Deck
variable (d : Deck ι n)
open CubePaths
variable [Fintype ι]

lemma transported (p : α) (x : ι → ℝ) (q : α) (s : Finset ι)
    (fix : panel h u (p*q) s = panel h u q s) :
    sq (G) (schedule h u p x) (panel h u q s) =
    sq (G) (schedule h u 1 x) (panel h u q s) := by
  have z := FairBridge.translated h u p 1 q x (indicator s)
  rw [mul_one] at z
  unfold panel at *
  rw [fix] at z
  exact z

theorem estimate {j : J} (e : j ≠ blank) {t : ℝ}
    (ht : 1 ≤ t) (tn : t^2 = (2:ℝ)^n) :
    sq (G) (panel h u 1 d.base) (panel h u d.jump d.base) ≤ 8/(2:ℝ)^n := by
  have w := d.middle_cost h u e
  have v := FairBridge.translated h u (d.turn j) 1 1 (d.middle j) (indicator (d.arm blank))
  rw [mul_one,d.middle_turn] at v
  have z : sq (G) (schedule h u 1 (d.middle j)) (panel h u (d.turn j) (d.arm blank)) = 1/2 :=
    v.trans w
  have a := invariant h u d.jump_arm
  have f := transported h u d.jump (d.middle j) 1 (d.arm blank) (by rw [mul_one,a])
  have g := transported h u d.jump (d.middle j) (d.turn j) (d.arm blank) (d.jump_turn h u j)
  rw [← tn]
  exact one_split_sharp h u d.jump (indicator d.base) (indicator (d.both j))
    (panel h u 1 (d.arm blank)) (panel h u (d.turn j) (d.arm blank)) ht
    (invariant h u (d.jump_both e)) (d.jump_negative h u j)
    w z (f.trans w) (g.trans z) (tn.symm ▸ d.separation h u e)

end Deck

theorem selector : FairBridge.SharpSelectorCost h := by
  intro k hk I _ _ v c a b _ ca cb pool e pa pc
  subst b
  let d : Deck I (2*k) := ⟨c,a,pool,ca,pa,pc⟩
  let j : Bits (Fin (2*k)) := fun _ => true
  have z : j ≠ blank := fun r => by
    have bad : true = false := congrFun r ⟨0,by omega⟩
    cases bad
  rw [FairBridge.indicator_as]
  exact d.estimate h v z (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k))
    (by rw [← pow_mul,mul_comm k])

theorem automatic : FairBridge.Sparse h :=
  FairBridge.sparse_of_bounds h (FairBridge.sharp_sparse h (selector h))

theorem controlled {k : ℕ} (hk : 0 < k) :
    FairBridge.gap h k ≤ 128/(2:ℝ)^(2*k) :=
  FairBridge.sharp_gap h (selector h) hk

#print axioms Deck.estimate
#print axioms selector
#print axioms automatic
#print axioms controlled
end
end Graviterra.Switching
