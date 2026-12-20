import TetraStereo.Combinatorics.FairBridgeCompare
import TetraStereo.Combinatorics.GridLift

/-! # Every finite positive wire has the required oriented comparison -/
namespace Graviterra.FairBridge
open Fintype SignedOrbit SignedSelection GridMetric BorrowedBit
open scoped Classical
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y]

theorem fair_pull {f : X → Bool} (hf : Fair f) (e : Y ≃ X) : Fair (f ∘ e) := by
  have h (a : Bool) : size (f ∘ e) a = size f a := by
    unfold size
    rw [← Finset.card_map e.toEmbedding]
    congr 1
    ext x
    rw [Finset.mem_map_equiv]
    simp
  exact (h true).trans (hf.trans (h false).symm)

theorem rate_pull (f g : X → Bool) (e : Y ≃ X) :
    rate (f ∘ e) (g ∘ e) = rate f g := by
  have h : mismatch (f ∘ e) (g ∘ e) = mismatch f g := by
    unfold mismatch
    rw [← Finset.card_map e.toEmbedding]
    congr 1
    ext x
    rw [Finset.mem_map_equiv]
    simp
  rw [rate,h,card_congr e]
  rfl

theorem fair_coord (i : X) : Fair (fun w : Bits X => w i) := by
  let e : Equiv.Perm (Bits X) := Equiv.piCongrRight
    (fun _ : X => Equiv.swap (α := Bool) false true)
  unfold Fair size
  rw [← Finset.card_map e.toEmbedding]
  congr 1
  ext x
  rw [Finset.mem_map_equiv]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  change Equiv.swap false true (x i) = true ↔ x i = false
  cases x i <;> simp

variable (u : X ↪ ℕ)

def positions : X ≃ ↥(Finset.univ.map u) :=
  Equiv.ofBijective (fun i => ⟨u i, Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)
    ⟨fun _ _ e => u.injective (congrArg Subtype.val e),by
      rintro ⟨a,ha⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ha
      exact ⟨i,rfl⟩⟩

def chart : Cube (Finset.univ.map u) ≃ Bits X :=
  Equiv.arrowCongr (positions u).symm (Equiv.refl Bool)

def answer (p : Equiv.Perm (Bits X)) (i : X) (x : Bits X) := p.symm x i

theorem wire_reads (p : Equiv.Perm (Bits X)) (i : X) :
    Reads (rename (lifted u p) (mark (u i) true 0)) (answer p i ∘ chart u) := by
  refine ⟨rfl,rfl,fair_pull (fair_pull (fair_coord i) p.symm) (chart u),fun x y => ?_⟩
  obtain ⟨x,rfl⟩ := (lifted u p).val.surjective x
  obtain ⟨y,rfl⟩ := (lifted u p).val.surjective y
  rw [rename_rel]
  have hit (z : World) : chart u (restrict (Finset.univ.map u) ((lifted u p).val z)) =
      p (z ∘ u) := funext (lifted_at u p z)
  simp only [Function.comp_apply,answer,hit,Equiv.symm_apply_apply]
  rfl

variable {S : Rules} (h : Output S)
local notation "G" => realized S

theorem wire_bound {k : ℕ} (hk : 0 < k) (b : SparseBounds h) (p q : Equiv.Perm (Bits X))
    (i j : X) (small : rate (answer p i) (answer q j) ≤ 2/(16:ℝ)^k) :
    (2:ℝ)^k * GridMetric.sq (G) (wire h (lifted u p) (u i) true)
      (wire h (lifted u q) (u j) true) ≤ 1024 := by
  have r := bound h hk b (wire_reads u p i) (wire_reads u q j)
    ((rate_pull _ _ (chart u)).le.trans small)
  rw [dist,Real.sq_sqrt (cost_nonneg _ _ _)] at r
  exact r

#print axioms rate_pull
#print axioms fair_coord
#print axioms wire_reads
#print axioms wire_bound
end
end Graviterra.FairBridge
