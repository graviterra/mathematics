import TetraStereo.Combinatorics.ShortSupport
import TetraStereo.Combinatorics.ShortMass

/-!
# Field-independent trees of bounded affine tests

A node includes every maximal support with at least two labels. The
height parameter counts remaining levels. There are no trees at
height zero. A node with no children uses the empty family.
-/

namespace Zakharov.Short
open EmptySimplexPacking Finset
open scoped Classical

inductive Tree (n : ℕ) : ℕ → (ι : Type) → [Fintype ι] → Type 1
  | node {k t : ℕ} {ι : Type} [Fintype ι]
      (A : Matrix (Fin (t+1)) ι ℤ) (ht : t ≤ k+1) (ha : Rows n A) (stop : terminal A)
      (below : ∀ S : Subtype (child A), Tree n k ↥S.val) : Tree n (k+1) ι

variable {n k d p : ℕ} {ι : Type} [Fintype ι] {K : Type} [Field K]

def Tree.fits : {k : ℕ} → {ι : Type} → [Fintype ι] → Tree n k ι → (ι → Fin d → K) → Prop
  | _, _, _, @Tree.node _ _ _ _ _ A _ _ _ below, X =>
    (∀ i, affine X (A.row i)) ∧
      ∀ S : Subtype (child A), (below S).fits (fun j => X j.val)

noncomputable def Tree.size : {k : ℕ} → {ι : Type} → [Fintype ι] → Tree n k ι → ℕ
  | _, _, _, @Tree.node _ _ _ _ _ _ _ _ _ below => 1 + ∑ S, (below S).size

def budget : ℕ → ℕ
  | 0 => 0
  | j+1 => 1 + 2^(j+1)*budget j

theorem Tree.size_le (T : Tree n k ι) : T.size ≤ budget k := by
  induction T with
  | @node k t ι _ A ht ha _ below ih =>
    rw [Tree.size,budget]
    apply Nat.add_le_add_left
    calc
      _ ≤ ∑ _ : Subtype (child A), budget k := sum_le_sum (fun i _ => ih i)
      _ = Fintype.card (Subtype (child A)) * budget k := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ ((child_count ha).trans
        (Nat.pow_le_pow_right (by decide) ht))

theorem Tree.five_size (T : Tree n 5 ι) : T.size ≤ 21025 :=
  T.size_le.trans (by decide +kernel)

theorem Tree.hollow [Fact p.Prime] (T : Tree n k ι) (X : ι → Fin d → ZMod p)
    (hf : T.fits X) (hn : 0 < n) (hp : cost n k < p) : Hollow p X := by
  induction T with
  | @node k t ι _ A ht ha _ below ih =>
    rw [Tree.fits] at hf
    intro f hz i j
    by_contra hne
    obtain ⟨w,hpos,hm,hi,hs⟩ := ShortMass.prime ha ((cost_mono hn ht).trans_lt hp)
      X hf.1 f hz
    obtain ⟨S,hS⟩ := descend hpos hm hi f ⟨i,j,hne⟩ hs
    have h := ih S (fun a => X a.val) (hf.2 S)
      ((cost_mono hn (Nat.le_succ k)).trans_lt hp)
    exact hne (congrArg Subtype.val (h (fun a => ⟨f a,hS a⟩) hz i j))

omit [Fintype ι] in
private def narrow (w : Comparison ι) (S : Finset ι) (h : ∀ i, w.left i ∈ S) :
    Comparison ↥S where
  len := w.len
  left := fun i => ⟨w.left i,h i⟩
  mixed := by
    obtain ⟨i,j,hn⟩ := w.mixed
    exact ⟨i,j,fun he => hn (congrArg Subtype.val he)⟩
  terms := w.terms
  right := fun j => ⟨w.right j,by
    obtain ⟨i,hi⟩ := w.support j
    rw [← hi]
    exact h i⟩
  support := by
    intro j
    obtain ⟨i,hi⟩ := w.support j
    exact ⟨i,Subtype.ext hi⟩
  coeff := w.coeff
  mass := w.mass

theorem Tree.unit (T : Tree n k ι) (X : Configuration ι d)
    (hf : T.fits (fun i j => (X i j : ℚ))) : UnitConfig X := by
  induction T with
  | @node k t ι _ A ht ha _ below ih =>
    rw [Tree.fits] at hf
    intro q hz
    obtain ⟨w,hpos,hm,hi,hs⟩ := ShortMass.rational A X hf.1 q hz
    obtain ⟨S,hS⟩ := descend hpos hm hi q.left q.mixed hs
    exact ih S (fun a => X a.val) (hf.2 S) (narrow q S.val hS) hz

assert_kernel_only Tree.five_size
assert_kernel_only Tree.hollow
assert_kernel_only Tree.unit
end Zakharov.Short
