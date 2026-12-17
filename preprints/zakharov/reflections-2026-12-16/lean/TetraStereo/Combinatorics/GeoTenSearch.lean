import TetraStereo.Combinatorics.GeoTenSearchCore

/-!
# A verifier for independence in finite hypergraphs

The search maintains a set of assumed members, and a mask of vertices
whose contribution is still to be bounded. At a block, at least one of
its unassumed vertices must be absent. Charge at most |D|−1 vertices and
remove D from the remaining mask. This handles both forced exclusions
and disjoint block bounds. Overlap can only weaken this estimate.
-/
namespace Zakharov.Ten

/-- Balanced indexing keeps the kernel lookups short. Nothing depends
on the pivot being correct. Every possible lookup returns a listed block. -/
inductive Book where
  | tip (edge : ℕ)
  | pair (pivot : ℕ) (left right : Book)

def Book.edges : Book → List ℕ
  | .tip e => [e]
  | .pair _ l r => l.edges ++ r.edges

def Book.lookup (i : ℕ) : Book → ℕ
  | .tip e => e
  | .pair p l r => if i < p then l.lookup i else r.lookup i

theorem Book.mem (B : Book) (i : ℕ) : B.lookup i ∈ B.edges := by
  induction B with
  | tip => simp [edges,lookup]
  | pair p l r hl hr =>
    rw [edges,lookup,List.mem_append]
    split
    · exact Or.inl hl
    · exact Or.inr hr

inductive Tree where
  | stop
  | charge (addr : ℕ) (next : Tree)
  | split (i : ℕ) (no yes : Tree)

def Tree.check (n cap : ℕ) (B : Book) (a u cost : ℕ) : Tree → Bool
  | .stop => decide (Count n u + cost ≤ cap)
  | .charge j t =>
    let e := B.lookup j
    let d := remove e a
    decide (e < 2^n) && t.check n cap B a (remove u d) (cost + (Count n d - 1))
  | .split i l r =>
    l.check n cap B a (remove u (2^i)) cost &&
    r.check n cap B (a ||| (2^i)) u cost

theorem Tree.sound {n cap s a u cost : ℕ} {B : Book} {t : Tree}
    (avoid : ∀ j, s &&& B.lookup j ≠ B.lookup j)
    (ha : Included a s) (ok : t.check n cap B a u cost = true) :
    Count n (s &&& u) + cost ≤ cap := by
  induction t generalizing a u cost with
  | stop =>
    rw [check,decide_eq_true_eq] at ok
    exact le_trans (Nat.add_le_add_right (count_and n s u) _) ok
  | charge j t ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    have h := ih ha ok.2
    have lo := strict ha ok.1 (avoid j)
    have hi := count_remove n s u (remove (B.lookup j) a)
    omega
  | split i l r hl hr =>
    rw [check,Bool.and_eq_true] at ok
    cases hi : s.testBit i with
    | false =>
      have h := hl ha ok.1
      rwa [drop_bit u hi] at h
    | true => exact hr (add_bit ha hi) ok.2

structure Cert where
  book : Book
  tree : Tree

def verify (n cap : ℕ) (blocks : List ℕ) (C : Cert) : Bool :=
  C.book.edges == blocks && C.tree.check n cap C.book 0 (2^n-1) 0

theorem exclude {n cap : ℕ} {blocks : List ℕ} {cert : Cert}
    (h : verify n cap blocks cert = true) {s : ℕ} (hs : s < 2^n)
    (avoid : ∀ e ∈ blocks, s &&& e ≠ e) : Count n s ≤ cap := by
  rw [verify,Bool.and_eq_true,beq_iff_eq] at h
  have hi : Included 0 s := by intro i hi; simp at hi
  have bound := Tree.sound (fun j => avoid _ (h.1 ▸ cert.book.mem j)) hi h.2
  simpa only [full_bits hs,Nat.add_zero] using bound

assert_kernel_only exclude
end Zakharov.Ten
