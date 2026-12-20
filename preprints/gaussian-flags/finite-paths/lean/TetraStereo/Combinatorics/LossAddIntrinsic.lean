import TetraStereo.Combinatorics.LossAdd
import TetraStereo.Combinatorics.LossGridIntrinsic

/-! # Addition depends only on the original pairwise losses

No relation between the three supplied codes is needed. Recode the
two inputs in their common chain. The intrinsic pair loss equation
determines the output on the original alphabet.
-/
namespace Graviterra.LossGrid.Code
open Radix Fintype GridMetric SignedSelection ChainFactor
noncomputable section
variable {A : Type} [Fintype A] [Nonempty A] {P Q R : ℝ → Setoid A}
  {S : Rules} (c : Clock) (h : Output S) (u : ∀ k, Fin (c.width k (card A)) ↪ ℕ)
local notation "G" => realized (Passage.Series.target (Passage.Family.series (Passage.universeOf h)))

theorem intrinsic_add (X : Code P) (Y : Code Q) (Z : Code R)
    (chain : ∀ a b, P a ≤ Q b ∨ Q b ≤ P a)
    (sum : ∀ x y, x ≠ y → loss R x y = loss P x y + loss Q x y) :
    Z.value c h u = plus (G) (X.value c h u) (Y.value c h u) := by
  obtain ⟨m,d,e,x,y,pos,ax,ay,rx,ry,_⟩ := common X.reads.path Y.reads.path chain
  have law := add_chart ax ay rx ry
  have eq : R = model e (x+y) := ext_loss Z.reads.path law.1
    (fun a b ne => (sum a b ne).trans (law.2 a b ne).symm)
  have az : Antitone (x+y) := fun _ _ l => add_le_add (ax l) (ay l)
  have rz : Reads R (x+y) e := eq.symm ▸ model_reads e (x+y)
  rw [X.intrinsic c h u ⟨m,d,pos,x,ax,e,rx⟩,Y.intrinsic c h u ⟨m,d,pos,y,ay,e,ry⟩,
    Z.intrinsic c h u ⟨m,d,pos,x+y,az,e,rz⟩]
  exact value_add c h u pos ax ay az rx ry rz

theorem exists_sum (X : Code P) (Y : Code Q)
    (chain : ∀ a b, P a ≤ Q b ∨ Q b ≤ P a) :
    ∃! R, SumLaw P Q R ∧ ∃ Z : Code R,
      Z.value c h u = plus (G) (X.value c h u) (Y.value c h u) := by
  obtain ⟨T,t,v⟩ := add_unique X.reads.path Y.reads.path chain
  obtain ⟨Z⟩ := exists_code t.1
  exact ⟨T,⟨t,Z,intrinsic_add c h u X Y Z chain t.2⟩,fun _ a => v _ a.1⟩

#print axioms intrinsic_add
#print axioms exists_sum
end
end Graviterra.LossGrid.Code
