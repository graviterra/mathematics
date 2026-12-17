import TetraStereo.Combinatorics.GeoSliceReduction

/-!
# Certificates for the narrow half-lattice cases

An even horizontal line comes with a closed interval of length two.
A point occurring in the support excludes all points whose connecting
segment leaves that interval at the line. Each leaf supplies an explicit
change of coordinates or a strictly shorter direction.
-/
namespace Zakharov.Slice.Half
open Finset
abbrev Pt := ℤ × ℤ
variable {m : ℕ} {x y : Row (Fin m)} {w : ℤ}

def Fits (x y : Row (Fin m)) :=
  ∃ M : Move, M.ok ∧ (∀ q, M.apply q 2 = q 2) ∧ ∃ k : Kind,
    ∀ i, accept k (M.twice (x i) (y i) 0) (M.twice (x i) (y i) 1)

def MinWidth (x y : Row (Fin m)) (w : ℤ) :=
  ∀ a b : ℤ, a ≠ 0 ∨ b ≠ 0 → ∃ i j, w ≤ a*(x j-x i)+b*(y j-y i)

def cross (r a : ℤ) (p q : Pt) : Prop :=
  p.2 ≤ r → r ≤ q.2 →
    2*a*(q.2-p.2) ≤ p.1*(q.2-r)+q.1*(r-p.2) ∧
    p.1*(q.2-r)+q.1*(r-p.2) ≤ (2*a+2)*(q.2-p.2)

instance (r a : ℤ) (p q : Pt) : Decidable (cross r a p q) := by
  unfold cross; infer_instance

def compatible (lines : List Pt) (p q : Pt) : Bool :=
  lines.all fun l => decide (cross l.1 l.2 p q ∧ cross l.1 l.2 q p)

def guarded (x y : Row (Fin m)) (lines : List Pt) :=
  ∀ i j, compatible lines (x i,y i) (x j,y j) = true

theorem cons {lines : List Pt} (prev : guarded x y lines) {r a : ℤ}
    (h : ∀ i j, y i ≤ r → r ≤ y j →
      2*a*(y j-y i) ≤ x i*(y j-r)+x j*(r-y i) ∧
      x i*(y j-r)+x j*(r-y i) ≤ (2*a+2)*(y j-y i)) :
    guarded x y ((r,a)::lines) := by
  intro i j
  change (decide _ && compatible lines _ _) = true
  rw [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨h i j,h j i⟩,prev i j⟩

instance (k : Kind) (u v : ℤ) : Decidable (accept k u v) := by
  cases k <;> simp only [accept,shape] <;> try infer_instance

inductive Tree where
  | thin (a b c : ℤ)
  | fit (M : Move) (k : Kind)
  | cut (p : Pt) (left right : Tree)

def Tree.check (w : ℤ) (ls : List Pt) (s : List Pt) : Tree → Bool
  | .thin a b c => decide (a ≠ 0 ∨ b ≠ 0) &&
      s.all fun p => decide (c ≤ a*p.1+b*p.2 ∧ a*p.1+b*p.2 < c+w)
  | .fit M k => M.ok && decide (M.t 2 = 0 ∧ M.a 2 0 = 0 ∧ M.a 2 1 = 0 ∧ M.a 2 2 = 1) &&
      s.all fun p => decide (accept k (M.twice p.1 p.2 0) (M.twice p.1 p.2 1))
  | .cut p left right =>
      left.check w ls (s.filter (· != p)) && right.check w ls (s.filter (compatible ls p))

theorem Tree.sound {ls : List Pt} (tree : Tree) (minimal : MinWidth x y w)
    (hg : guarded x y ls) (s : List Pt) (mem : ∀ i, (x i,y i) ∈ s)
    (ok : tree.check w ls s = true) : Fits x y := by
  induction tree generalizing s with
  | thin a b c =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨i,j,le⟩ := minimal a b ok.1
    have e (u) : c ≤ a*x u+b*y u ∧ a*x u+b*y u < c+w :=
      of_decide_eq_true (List.all_eq_true.mp ok.2 _ (mem u))
    exfalso
    linarith only [le,(e i).1,(e j).2]
  | fit M k =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨inv,t,a,b,c⟩,cover⟩ := ok
    refine ⟨M,inv,fun q => by simp [Move.apply,Fin.sum_univ_succ,a,b,c,t],k,fun i => ?_⟩
    have hv := List.all_eq_true.mp cover _ (mem i)
    simp only [decide_eq_true_eq] at hv
    exact hv
  | cut p l r ihl ihr =>
    simp only [check,Bool.and_eq_true] at ok
    by_cases ex : ∃ i, (x i,y i) = p
    · obtain ⟨i,rfl⟩ := ex
      exact ihr _ (fun j => List.mem_filter.mpr ⟨mem j,hg i j⟩) ok.2
    · exact ihl _ (fun j => List.mem_filter.mpr ⟨mem j,by
        simp [show (x j,y j) ≠ p from fun h => ex ⟨j,h⟩]⟩) ok.1

assert_kernel_only Tree.sound
end Zakharov.Slice.Half
