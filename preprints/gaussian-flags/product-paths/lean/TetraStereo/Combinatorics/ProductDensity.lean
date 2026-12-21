import TetraStereo.Combinatorics.LossGridIntrinsic

/-! # Simultaneous decoding of a product and its factors

Read the individual factor digits as one family indexed by a dependent
sum. This gives a third view alongside the original product word and the
chosen path code on the product. Their common set handles every threshold
and is invariant under arbitrary permutations of the whole alphabet.
-/
namespace Graviterra.LossGrid
open Fintype Radix Filter Topology
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {P : ∀ i, ℝ → Setoid (A i)} {R : ℝ → Setoid (∀ i, A i)}
    (c : Clock) (B : ∀ i, Code (P i)) (C : Code R)

namespace ProductDensity

abbrev digit (p : Σ i, Fin (B i).m) := (B p.1).digits p.2

def package : (∀ i, A i) ≃ (∀ p, digit B p) :=
  (Equiv.piCongrRight fun i => (B i).e).trans
    (Equiv.piCurry fun i => (B i).digits).symm

def separate : View c (∀ i, A i) := (c.product (digit B)).pull (package B)

omit [∀ i, Nonempty (A i)] in
theorem split_good {k : ℕ} (x : c.Words (∀ i, A i) k) :
    x ∈ (separate c B).good k ↔
      ∀ i, c.split A k x i ∈ ((B i).view c).good k := by
  unfold separate Code.view View.pull Clock.product
  simp only [Finset.mem_map_equiv,mem_piFinset]
  exact ⟨fun h i j => h ⟨i,j⟩,fun h p => h p.1 p.2⟩

def views : Option Bool → View c (∀ i, A i)
  | none => c.product A
  | some false => C.view c
  | some true => separate c B

def core (k : ℕ) : Finset (c.Bits (∀ i, A i) k) :=
  (View.common (views c B C) k).image (c.send _ k)

theorem density :
    Tendsto (fun k => ((core c B C k).card : ℝ) / card (c.Bits (∀ i, A i) k))
      atTop (𝓝 1) := by
  have eq (k : ℕ) : (core c B C k).card = (View.common (views c B C) k).card :=
    Finset.card_image_of_injOn (fun _ a _ b =>
      c.sends _ k (View.saved _ a) (View.saved _ b))
  simp_rw [eq,Clock.bits_card]
  have t := View.fraction (views c B C) none
  simp_rw [View.size] at t
  exact t

theorem stable (k : ℕ) {z : c.Bits (∀ i, A i) k} (hz : z ∈ core c B C k)
    (f : Equiv.Perm (∀ i, A i)) :
    (c.code _ k).act f z ∈ core c B C k := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  exact Finset.mem_image.mpr ⟨f ∘ x,View.stable _ hx f,
    (Code.match_word c (View.saved _ hx) f).symm⟩

end ProductDensity
open ProductDensity

theorem product_dense :
    ∃ K : ∀ k, Finset (c.Bits (∀ i, A i) k),
      Tendsto (fun k => ((K k).card : ℝ) / card (c.Bits (∀ i, A i) k)) atTop (𝓝 1) ∧
      ∀ k z, z ∈ K k → ∃ x : c.Words (∀ i, A i) k,
        z = c.send _ k x ∧ x ∈ c.saved _ k ∧ x ∈ (C.view c).good k ∧
        x ∈ (c.product A).good k ∧
        ∀ i, c.split A k x i ∈ c.saved (A i) k ∧
          c.split A k x i ∈ ((B i).view c).good k ∧
          ((c.product A).link k).symm z i = c.send (A i) k (c.split A k x i) := by
  refine ⟨core c B C,ProductDensity.density c B C,?_⟩
  intro k z hz
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  have a := View.saved (views c B C) hx
  have b : x ∈ (c.product A).good k := View.mem (views c B C) hx none 1
  have e : (c.product A).link k ((c.product A).encode k x) = c.send _ k x :=
    ((c.product A).alignment k).choose_spec x b a
  refine ⟨x,rfl,a,View.mem (views c B C) hx (some false) 1,b,fun i => ?_⟩
  have w : c.split A k x ∈ piFinset (fun i => c.saved (A i) k) :=
    Finset.mem_map_equiv.mp b
  refine ⟨mem_piFinset.mp w i,(split_good c B x).mp
    (View.mem (views c B C) hx (some true) 1) i,?_⟩
  rw [← e,Equiv.symm_apply_apply]
  rfl

#print axioms ProductDensity.split_good
#print axioms ProductDensity.density
#print axioms ProductDensity.stable
#print axioms product_dense
end
end Graviterra.LossGrid
