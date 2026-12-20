import TetraStereo.Combinatorics.RadixAgreement
import TetraStereo.Combinatorics.RadixRemainder

/-! # Local and global relabelings agree simultaneously off a vanishing fraction

Acting on each coordinate separately preserves the block decomposition
exactly. Acting via the whole alphabet composes exactly even for permutations
that mix factors. A single set of bit strings compares both implementations
for every coordinatewise relabeling at once.
-/
namespace Graviterra.Radix.Clock
open Filter Topology Fintype Equiv
open scoped Classical
noncomputable section
variable (c : Clock) {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : ι → Type) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] (k : ℕ)

abbrev bundle := fun _ : Unit => c.product D
abbrev Blocks := ∀ i, c.Bits (D i) k

def localMap (g : ∀ i, Perm (D i)) : Perm (c.Blocks D k) :=
  Equiv.piCongrRight fun i => (c.code (D i) k).act (g i)

def globalMap (g : ∀ i, Perm (D i)) : Perm (c.Blocks D k) :=
  (c.product D).route (c.product D) k (Equiv.piCongrRight g)

def shared : Finset (c.Blocks D k) :=
  (View.common (c.bundle D) k).image ((c.product D).encode k)

theorem together (x : c.Blocks D k) (hx : x ∈ c.shared D k) (g : ∀ i, Perm (D i)) :
    c.globalMap D k g x = c.localMap D k g x := by
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hx
  have h : w ∈ (c.product D).good k := View.mem (c.bundle D) hw () 1
  have splitgood : ∀ i, c.split D k w i ∈ c.saved (D i) k := by
    apply mem_piFinset.mp
    exact Finset.mem_map_equiv.mp h
  have eq := View.commute (c.bundle D) hw () () (Equiv.piCongrRight g)
  unfold globalMap
  change (c.bundle D ()).route (c.bundle D ()) k _ ((c.bundle D ()).encode k w) = _
  rw [eq]
  funext i
  let z := c.split D k w i
  have a : z ∈ c.saved (D i) k := splitgood i
  have b : (g i ∘ z) ∈ c.saved (D i) k := (c.code (D i) k).stable (g i) _ a
  change c.send (D i) k (g i ∘ z) = (c.code (D i) k).act (g i) (c.send (D i) k z)
  rw [c.send_eq _ k a,c.send_eq _ k b]
  exact (c.equivariant (D i) k (g i) ⟨z,a⟩).symm

theorem size_shared : (c.shared D k).card = (View.common (c.bundle D) k).card := by
  apply Finset.card_image_of_injOn
  exact fun _ hw _ hv => (c.product D).inj k
    (View.mem (c.bundle D) hw () 1) (View.mem (c.bundle D) hv () 1)

theorem shared_density :
    Tendsto (fun j => ((c.shared D j).card : ℝ) / card (c.Blocks D j)) atTop (𝓝 1) := by
  simp_rw [size_shared]
  exact View.fraction (c.bundle D) ()

#print axioms together
#print axioms size_shared
#print axioms shared_density
end
end Graviterra.Radix.Clock
