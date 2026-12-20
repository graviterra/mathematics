import TetraStereo.Combinatorics.AlphabetPlacementBlocks
import TetraStereo.Combinatorics.AlphabetProfile
import TetraStereo.Combinatorics.AlphabetJoint

/-!
# A common padded code for a replication diagram

Each source and its copies use the maximum of their bit requirements.
Every copy map is a genuine permutation of the bit world. A single good
set on the source suffices for all copies, columns and observations.
-/
namespace Graviterra.AlphabetPlacement
open SignedOrbit SignedSelection Alphabet Fintype Real
noncomputable section

structure Format where
  arity : ℕ
  radix : Fin arity → ℕ
  pos : ∀ i, 0 < radix i

namespace Format
variable (A B : Format) (n w : ℕ)

abbrev space := Outcomes A.radix
abbrev need := lengthBits A.radix n
abbrev storage := Inputs A.radix n × Fin (2 ^ (w - A.need n))
def code := (block A.pos n).pad (2 ^ (w - A.need n))

def powers (f : A.space ≃ B.space) : Words A.radix n ≃ Words B.radix n :=
  (Equiv.piComm (fun i (_ : Fin n) => Fin (A.radix i))).trans
    ((Equiv.arrowCongr (Equiv.refl (Fin n)) f).trans
      (Equiv.piComm (fun i (_ : Fin n) => Fin (B.radix i))).symm)

theorem observe {X : Type} (f : A.space ≃ B.space) (r : B.space → X)
    (a : Words A.radix n) :
    observeWord r n (powers A B n f a) = observeWord (r ∘ f) n a := rfl

theorem storageCard (h : A.need n ≤ w) :
    card (A.storage n w) = 2 ^ w := by
  rw [card_prod,card_fin,sizeBits,← pow_add,Nat.add_sub_of_le h]

theorem paddedLoss :
    (A.code n w).loss * 2 ^ slack n ≤ A.arity * card (A.storage n w) := by
  have h := blockLoss A.pos n
  rw [card_fin] at h
  unfold code storage
  rw [Rectangle.loss_pad,card_prod,card_fin,mul_right_comm,← mul_assoc]
  exact Nat.mul_le_mul_right _ h

theorem matchPadded (ha : A.need n ≤ w) (hb : B.need n ≤ w) (f : A.space ≃ B.space)
    {K : ℕ} (sa : A.arity ≤ K) (sb : B.arity ≤ K) :
    ∃ e : A.storage n w ≃ B.storage n w, ∃ G : Finset (A.storage n w),
      (card (A.storage n w) - G.card) * 2 ^ slack n ≤ K * card (A.storage n w) ∧
      ∀ a ∈ G, (B.code n w).read (e a) = powers A B n f ((A.code n w).read a) := by
  have size := (A.storageCard n w ha).trans (B.storageCard n w hb).symm
  obtain ⟨e,G,hg,good⟩ := (A.code n w).matchWords (B.code n w) size (powers A B n f)
  refine ⟨e,G,?_,good⟩
  have loss : card (A.storage n w) - G.card = max (A.code n w).loss (B.code n w).loss := by
    rw [← hg,Nat.add_sub_cancel_left]
  rw [loss]
  rcases le_total (A.code n w).loss (B.code n w).loss with l|l
  · rw [max_eq_right l,size]
    exact (B.paddedLoss n w).trans (Nat.mul_le_mul_right _ sb)
  · rw [max_eq_left l]
    exact (A.paddedLoss n w).trans (Nat.mul_le_mul_right _ sa)
end Format

/-- The source is indexed by none, its disjoint copies by some k. -/
structure Diagram {d : ℕ} (q : Fin d → ℕ) where
  format : ∀ i, Option (Fin (q i)) → Format
  move : ∀ i k, (format i none).space ≃ (format i (some k)).space

private theorem simultaneous {J A : Type} [Fintype J] [Fintype A]
    (G : J → Finset A) {K N : ℕ}
    (h : ∀ i, (card A - (G i).card) * N ≤ K * card A) :
    ∃ S : Finset A, (card A - S.card) * N ≤ card J * K * card A ∧
      ∀ i, S ⊆ G i := by
  classical
  suffices ∀ t : Finset J, ∃ S : Finset A,
      (card A - S.card) * N ≤ t.card * K * card A ∧ ∀ i ∈ t, S ⊆ G i by
    simpa using this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨Finset.univ,by simp,by simp⟩
  | @insert i t hi ih =>
    obtain ⟨S,b,all⟩ := ih
    refine ⟨S ∩ G i,?_,?_⟩
    · rw [Finset.card_insert_of_notMem hi,add_mul,one_mul]
      exact intersectLoss S (G i) b (h i)
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact Finset.inter_subset_right
      · exact Finset.inter_subset_left.trans (all j hj)

namespace Diagram
variable {d : ℕ} {q : Fin d → ℕ} (D : Diagram q) (n : ℕ)

def width (i : Fin d) := Finset.univ.sup (fun k => (D.format i k).need n)
def bound (i : Fin d) := Finset.univ.sup (fun k => (D.format i k).arity)
abbrev source (i : Fin d) := (D.format i none).storage n (D.width n i)
abbrev target (j : Index q) := (D.format j.1 (some j.2)).storage n (D.width n j.1)

theorem fits (i : Fin d) (k : Option (Fin (q i))) :
    (D.format i k).need n ≤ D.width n i := Finset.le_sup (f := fun j =>
      (D.format i j).need n) (Finset.mem_univ k)

theorem bounded (i : Fin d) (k : Option (Fin (q i))) :
    (D.format i k).arity ≤ D.bound i := Finset.le_sup (f := fun j =>
      (D.format i j).arity) (Finset.mem_univ k)

def moveAll (i : Fin d) : ∀ k, (D.format i none).space ≃ (D.format i k).space
  | none => Equiv.refl _
  | some k => D.move i k

/-- The cost of the common width does not grow with the number of copies. -/
theorem overhead (i : Fin d) (k : Option (Fin (q i))) :
    ((D.width n i - (D.format i k).need n : ℕ) : ℝ) ≤ D.bound i * (√(n:ℝ) + 2) := by
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun j => (D.format i j).need n)
  unfold width
  rw [hj]
  let e := (D.moveAll i k).symm.trans (D.moveAll i j)
  have p := blockPadding (D.format i k).pos (D.format i j).pos n
    (Format.powers _ _ n e)
  rw [card_fin] at p
  exact p.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (D.bounded i j)) (by positivity))

/-- Each copy has the prescribed word bijection. One input set covers all
copies of a source, so observations may be chosen after the placement. -/
theorem place (hd : 0 < d) (hq : ∀ i, 0 < q i) :
    ∃ f : ∀ j : Index q, D.source n j.1 ≃ D.target n j,
    ∃ L : Layout q (D.source n) (D.target n) f,
    ∃ G : ∀ i, Finset (D.source n i),
      (∀ i, (card (D.source n i) - (G i).card) * 2 ^ slack n ≤
        q i * D.bound i * card (D.source n i)) ∧
      ∀ j : Index q, ∀ x : World, L.left j.1 (restrict (L.src j.1) x) ∈ G j.1 →
        ((D.format j.1 (some j.2)).code n (D.width n j.1)).read
          (L.right j (restrict (L.dst j) ((L.g j).val x))) =
        Format.powers _ _ n (D.move j.1 j.2)
          (((D.format j.1 none).code n (D.width n j.1)).read
            (L.left j.1 (restrict (L.src j.1) x))) := by
  choose f S H M using fun j : Index q =>
    Format.matchPadded _ _ n (D.width n j.1) (D.fits n j.1 none)
      (D.fits n j.1 (some j.2)) (D.move j.1 j.2)
      (D.bounded j.1 none) (D.bounded j.1 (some j.2))
  obtain ⟨L⟩ := realize hd hq (B := D.target n) (A := D.source n) (D.width n)
    (fun i => Format.storageCard _ _ _ (D.fits n i none)) f
  choose G b all using fun i : Fin d => simultaneous (J := Fin (q i)) (A := D.source n i)
    (K := D.bound i) (N := 2 ^ slack n) (fun k => S ⟨i,k⟩) (fun k => H ⟨i,k⟩)
  refine ⟨f,L,G,?_,?_⟩
  · intro i
    simpa only [card_fin] using b i
  · intro j x hx
    rw [L.apply_word]
    exact M j _ (all j.1 j.2 hx)

end Diagram
#print axioms Format.matchPadded
#print axioms Diagram.overhead
#print axioms Diagram.place
end
end Graviterra.AlphabetPlacement
