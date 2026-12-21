import TetraStereo.Combinatorics.LossGridIntrinsic

/-! # Matching the reference cubes of two equivalent alphabets

The reference route depends only on the alphabet bijection and the
clock. For any later pair of path codes, three simultaneous views
suffice to compare all threshold relations on a set of density one.
-/
namespace Graviterra.LossGrid.Across
open Fintype Radix Filter Topology
open scoped Classical
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (c : Clock) (f : A ≃ B)

/-- The saved-word encoding itself as a presentation. -/
def base (X : Type) [Fintype X] [Nonempty X] : View c X where
  bits := c.Bits X
  fin _ := inferInstance
  size := c.bits_card X
  good := c.saved X
  encode := c.send X
  inj := c.sends X
  density := c.word_density X

def route (k : ℕ) : c.Bits A k ≃ c.Bits B k := (((base c B).pull f).link k).symm

omit [Nonempty A] in
theorem on_word {k : ℕ} {x : c.Words A k}
    (a : x ∈ c.saved A k) (b : f ∘ x ∈ c.saved B k) :
    route c f k (c.send A k x) = c.send B k (f ∘ x) := by
  have t : x ∈ ((base c B).pull f).good k := Finset.mem_map_equiv.mpr b
  apply (route c f k).symm.injective
  rw [Equiv.symm_apply_apply]
  exact ((((base c B).pull f).alignment k).choose_spec x t a).symm

variable {P : ℝ → Setoid A} {Q : ℝ → Setoid B} (X : Code P) (Y : Code Q)

def views : Option Bool → View c A
  | none => (base c B).pull f
  | some false => X.view c
  | some true => (Y.view c).pull f

theorem dense_match (same : ∀ t x y, (P t).r x y ↔ (Q t).r (f x) (f y)) :
    ∃ K : ∀ k, Finset (c.Bits A k),
      Tendsto (fun k => ((K k).card : ℝ) / card (c.Bits A k)) atTop (𝓝 1) ∧
      ∀ k t z, z ∈ K k → ∀ w, w ∈ K k →
        ((X.lift c k t).r z w ↔ (Y.lift c k t).r (route c f k z) (route c f k w)) := by
  let v := views c f X Y
  refine ⟨fun k => (View.common v k).image (c.send A k),?_,?_⟩
  · apply (View.fraction v none).congr'
    refine Eventually.of_forall fun k => ?_
    dsimp only
    rw [(v none).size,c.bits_card,Finset.card_image_of_injOn]
    exact fun _ a _ b => c.sends A k (View.saved v a) (View.saved v b)
  intro k t z hz w hw
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hw
  have good (r : c.Words A k) (hr : r ∈ View.common v k) :
      f ∘ r ∈ c.saved B k ∧ f ∘ r ∈ (Y.view c).good k :=
    ⟨Finset.mem_map_equiv.mp (View.mem v hr none 1),
      Finset.mem_map_equiv.mp (View.mem v hr (some true) 1)⟩
  obtain ⟨sx,ax⟩ := good x hx
  obtain ⟨sy,ay⟩ := good y hy
  have x0 := View.saved v hx
  have y0 := View.saved v hy
  rw [on_word c f x0 sx,on_word c f y0 sy,
    X.decode c k t (x := x) (y := y) (View.mem v hx (some false) 1) (View.mem v hy (some false) 1) x0 y0,
    Y.decode c k t ax ay sx sy]
  exact forall_congr' fun j => same _ _ _

#print axioms on_word
#print axioms dense_match
end
end Graviterra.LossGrid.Across
