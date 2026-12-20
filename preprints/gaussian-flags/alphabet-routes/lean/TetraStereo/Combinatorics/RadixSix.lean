import TetraStereo.Combinatorics.RadixFactors

/-! # Strict inequality at every finite stage, equality in density

A flip of a binary factor has no fixed strings when applied locally.
On an alphabet with an odd prime factor the full-alphabet implementation
fixes a string. This separates the two maps even as their agreement tends
to one. The claim concerns these implementations.
-/
namespace Graviterra.Radix.Clock
open Filter Topology Fintype Equiv
open scoped Classical
noncomputable section
variable (c : Clock) (A : Type) [Fintype A] (k : ℕ)

theorem no_fixed (d : card A = 2) (g : Perm A) (moves : ∀ a, g a ≠ a)
    (x : c.Bits A k) : (c.code A k).act g x ≠ x := by
  have size : card (c.Words A k) = card (c.Bits A k) := by
    rw [c.bits_card,d,c.two]
    simp only [Words,card_fun,card_fin,d]
  have h := c.count A k
  rw [size,Nat.sub_self,mul_zero] at h
  have eq : card ↥(c.code A k).words = card (c.Bits A k) := by
    apply Nat.le_antisymm (Fintype.card_le_of_embedding (c.code A k).put)
    rw [card_coe]
    exact Nat.le_of_sub_eq_zero (Nat.eq_zero_of_le_zero h)
  obtain ⟨w,rfl⟩ := ((Fintype.bijective_iff_injective_and_card (c.code A k).put).mpr
    ⟨(c.code A k).put.injective,eq⟩).2 x
  rw [equivariant]
  intro e
  exact moves (w.val (c.first k))
    (congrFun (congrArg Subtype.val ((c.code A k).put.injective e)) (c.first k))

theorem distinct {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : ι → Type) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (g : ∀ i, Perm (D i)) (i : ι) (d : card (D i) = 2) (moves : ∀ a, g i a ≠ a)
    {p : ℕ} (hp : p.Prime) (h : p ∣ card (∀ i, D i)) (ne : p ≠ 2) :
    c.globalMap D k g ≠ c.localMap D k g := by
  obtain ⟨x,hx⟩ := c.global_fixed (∀ i, D i) k hp h ne (c.product D)
  have e : c.globalMap D k g x = x := hx (Equiv.piCongrRight g)
  intro r
  rw [r] at e
  exact c.no_fixed (D i) k d (g i) moves (x i) (congrFun e i)

def six : Bool → Type
  | false => Bool
  | true => Fin 3

instance sixFin : ∀ i, Fintype (six i)
  | false => inferInstanceAs (Fintype Bool)
  | true => inferInstanceAs (Fintype (Fin 3))

instance sixPop : ∀ i, Nonempty (six i)
  | false => ⟨false⟩
  | true => ⟨(0 : Fin 3)⟩

def flip : ∀ i, Perm (six i)
  | false => Equiv.swap (α := Bool) false true
  | true => Equiv.refl (Fin 3)

theorem six_outcomes : card (∀ i, six i) = 6 := by
  rw [card_pi, Fintype.prod_bool]
  exact show card (Fin 3) * card Bool = 6 by simp

theorem six_limit :
    (∀ n, c.globalMap six n flip ≠ c.localMap six n flip) ∧
    (∀ n, ∀ x ∈ c.shared six n, c.globalMap six n flip x = c.localMap six n flip x) ∧
    Tendsto (fun n => ((c.shared six n).card : ℝ) / card (c.Blocks six n)) atTop (𝓝 1) := by
  refine ⟨fun n => c.distinct n six flip false Fintype.card_bool ?_
    (p := 3) (by decide) (by rw [six_outcomes]; decide) (by decide),
    fun n x h => c.together six n x h flip,c.shared_density six⟩
  intro a
  change Equiv.swap false true (show Bool from a) ≠ (show Bool from a)
  cases a <;> simp

#print axioms no_fixed
#print axioms distinct
#print axioms six_outcomes
#print axioms six_limit
end
end Graviterra.Radix.Clock
