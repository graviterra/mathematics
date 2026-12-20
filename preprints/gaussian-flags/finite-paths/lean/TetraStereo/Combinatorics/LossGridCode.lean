import TetraStereo.Combinatorics.LossGridOrder
import TetraStereo.Combinatorics.LossGridPath
import TetraStereo.Combinatorics.ChainFactorCombine
import TetraStereo.Combinatorics.FrameRoutePathProduct

/-! # A binary path for every finite equal-cell path

All codes for a given alphabet use the same physical cube. A code is
allowed to split tied losses into several consecutive digits.
-/
namespace Graviterra.LossGrid
open CubeAdapt Fintype
open scoped Classical
noncomputable section
open Radix FrameRoute Filter Topology
variable {A : Type} [Fintype A] {P : ℝ → Setoid A}

structure Code {X : Type} (P : ℝ → Setoid X) where
  m : ℕ
  d : Fin m → ℕ
  pos : ∀ i, 1 < d i
  t : Fin m → ℝ
  anti : Antitone t
  e : X ≃ (∀ i, Fin (d i))
  reads : ChainFactor.Reads P t e

theorem exists_code [Nonempty A] (p : Path P) : Nonempty (Code P) := by
  obtain ⟨m,d,t,e,h,s,_,r⟩ := ChainFactor.coordinates p
  exact ⟨⟨m,d,h,t,s.antitone,e,r⟩⟩

namespace Code
variable (B : Code P) (c : Clock) (k : ℕ)
abbrev digits := fun i => Fin (B.d i)

instance pop : ∀ i, Nonempty (B.digits i) := fun i => ⟨⟨0,Nat.zero_lt_one.trans (B.pos i)⟩⟩

def view : View c A := (c.product B.digits).pull B.e
def bits (i : Fin B.m) := c.width k (card (B.digits i))

lemma budget : ∑ i, B.bits c k i = c.width k (card A) := by
  rw [card_congr B.e]
  exact (c.width_pi B.digits k).symm

def chart : c.Bits A k ≃ Word (c.width k (card A)) :=
  ((B.view c).link k).symm.trans (flatten (B.bits c k) (B.budget c k))

def scores := repeatLoss (B.bits c k) (B.budget c k) (fun i => envelope c (B.t i) k)

def lift := cuts (B.chart c k) (B.scores c k)

lemma is_path : Path (B.lift c k) := path _ _

lemma ordered : Antitone (B.scores c k) := by
  intro i j hij
  exact div_le_div_of_nonneg_right (B.anti (slots_mono _ (B.budget c k) hij))
    (Real.sqrt_nonneg _)

lemma times_eq :
    (times (B.lift c k) : Fin (c.width k (card A)) → ℝ) = B.scores c k :=
  exact_times _ _ (B.ordered c k)

lemma envelope_exists : ∃ M : ℝ, ∀ k i, |times (B.lift c k) (n := c.width k (card A)) i| ≤
    envelope c M k := by
  obtain ⟨M,hM⟩ := (Set.finite_range (fun i => |B.t i|)).bddAbove
  refine ⟨M,fun l i => ?_⟩
  rw [B.times_eq c l,scores,repeatLoss,envelope,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right (hM (Set.mem_range_self _)) (Real.sqrt_nonneg _)

#print axioms exists_code
#print axioms is_path
#print axioms times_eq
#print axioms envelope_exists
end Code
end
end Graviterra.LossGrid
