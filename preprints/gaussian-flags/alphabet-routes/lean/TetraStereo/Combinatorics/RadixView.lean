import TetraStereo.Combinatorics.RadixAction
import TetraStereo.Combinatorics.AlphabetRectangle

/-! # Binary presentations of the same alphabet

A presentation can use separate bit blocks for each factor. Its total
width depends only on the size of the alphabet. The encoding need only
be injective on a set of words with density tending to one.
-/
namespace Graviterra.Radix
open Filter Topology Fintype Equiv
open scoped Classical
noncomputable section

structure View (c : Clock) (A : Type) [Fintype A] where
  bits : ℕ → Type
  fin : ∀ k, Fintype (bits k)
  size : ∀ k, @card (bits k) (fin k) = 2 ^ c.width k (card A)
  good : ∀ k, Finset (c.Words A k)
  encode : ∀ k, c.Words A k → bits k
  inj : ∀ k, Set.InjOn (encode k) (good k)
  density : Tendsto (fun k => ((good k).card : ℝ) / card (c.Words A k)) atTop (𝓝 1)

attribute [instance] View.fin

namespace Clock
variable (c : Clock) (A : Type) [Fintype A]

def send (k : ℕ) (w : c.Words A k) : c.Bits A k :=
  if h : w ∈ c.saved A k then (c.code A k).put ⟨w,h⟩ else fun _ => false

theorem send_eq (k : ℕ) {w : c.Words A k} (h : w ∈ c.saved A k) :
    c.send A k w = (c.code A k).put ⟨w,h⟩ := dif_pos h

theorem sends (k : ℕ) : Set.InjOn (c.send A k) (c.saved A k) := by
  intro w hw v hv e
  rw [send_eq _ _ _ hw,send_eq _ _ _ hv] at e
  exact congrArg Subtype.val ((c.code A k).put.injective e)

theorem bits_card (k : ℕ) : card (c.Bits A k) = 2 ^ c.width k (card A) := by
  simp only [Bits,card_fun,card_bool,card_fin]

theorem width_pi {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : ι → Type) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] (k : ℕ) :
    c.width k (card (∀ i, D i)) = ∑ i, c.width k (card (D i)) := by
  rw [card_pi]
  suffices ∀ s : Finset ι, c.width k (∏ i ∈ s, card (D i)) =
      ∑ i ∈ s, c.width k (card (D i)) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [one]
  | @insert i s e ih =>
    rw [Finset.prod_insert e,Finset.sum_insert e,
      c.mul k Fintype.card_pos (Finset.prod_pos fun j _ => Fintype.card_pos),ih]

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  (D : ι → Type) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]

def split (k : ℕ) : c.Words (∀ i, D i) k ≃ (∀ i, c.Words (D i) k) :=
  Equiv.piComm (fun (_ : Fin (c.n k)) i => D i)

def product : View c (∀ i, D i) where
  bits k := ∀ i, c.Bits (D i) k
  fin _ := inferInstance
  size k := by
    change card (∀ i, c.Bits (D i) k) = _
    rw [card_pi,width_pi,← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => c.bits_card (D i) k
  good k := (piFinset fun i => c.saved (D i) k).map (c.split D k).symm.toEmbedding
  encode k w i := c.send (D i) k (c.split D k w i)
  inj := by
    intro k w hw v hv e
    have mem (x : c.Words (∀ i, D i) k)
        (r : x ∈ (piFinset fun i => c.saved (D i) k).map (c.split D k).symm.toEmbedding) :
        ∀ i, c.split D k x i ∈ c.saved (D i) k := by
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp r
      simpa only [coe_toEmbedding,apply_symm_apply] using
        (show ∀ i, y i ∈ c.saved (D i) k from mem_piFinset.mp hy)
    exact (c.split D k).injective (funext fun i =>
      c.sends (D i) k (mem w hw i) (mem v hv i) (congrFun e i))
  density := by
    have h := tendsto_finset_prod Finset.univ fun i _ => c.word_density (D i)
    simp only [Finset.prod_const_one] at h
    apply h.congr'
    refine Eventually.of_forall fun k => ?_
    dsimp only
    rw [Finset.card_map,card_piFinset,card_congr (c.split D k),card_pi,
      Nat.cast_prod,Nat.cast_prod,Finset.prod_div_distrib]

end Clock

namespace View
variable {c : Clock} {A B : Type} [Fintype A] [Fintype B] (v : View c A)

/-- Express a presentation in any chosen reference alphabet. -/
def pull (e : B ≃ A) : View c B where
  bits := v.bits
  fin := v.fin
  size k := by rw [card_congr e]; exact v.size k
  good k := (v.good k).map (Equiv.arrowCongr (Equiv.refl (Fin (c.n k))) e).symm.toEmbedding
  encode k x := v.encode k (e ∘ x)
  inj := by
    intro k w hw y hy h
    let f := Equiv.arrowCongr (Equiv.refl (Fin (c.n k))) e
    apply f.injective
    apply v.inj k _ _ h
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hw
      change f (f.symm z) ∈ v.good k
      rwa [apply_symm_apply]
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
      change f (f.symm z) ∈ v.good k
      rwa [apply_symm_apply]
  density := by
    apply v.density.congr'
    refine Eventually.of_forall fun k => ?_
    simp only [Finset.card_map,Clock.Words,card_fun,card_congr e]

end View
#print axioms Clock.width_pi
#print axioms Clock.product
#print axioms View.pull
end
end Graviterra.Radix
