import TetraStereo.Combinatorics.ShortExactTriangle
import TetraStereo.Combinatorics.ShortExactCapsFlat

/-!
# Affine coordinates on one side

A side with no independent pair of residual readings admits at most
two nonconstant short directions. The same terminal test must work
over the auxiliary prime. There the side fits in dimension four.
-/
namespace Zakharov.Transport.Trio
open Finset Specialize.Triple ShortDimension Last Short EmptySimplexPacking
variable {m n t p q : ℕ} {K : Type} [Field K]
    {B : Configuration (Fin m) 2} {k : Fin 3}

def along (B : Configuration (Fin m) 2) (k : Fin 3) (i : Fin m) := if k = 0 then B i 1 else B i 0

theorem along_affine (e : Fin n → Fin m) (he : ∀ i, e i ∈ side B k)
    (v : Fin 2 → K) :
    ∃ a b : K, ∀ i, ∑ j, v j * (B (e i) j : K) = a + b * (along B k (e i) : K) := by
  have h (i) : levels B k (e i) = 0 := (mem_filter.mp (he i)).2
  fin_cases k
  · refine ⟨0,v 1,fun i => ?_⟩
    have h₀ : B (e i) 0 = 0 := h i
    simp [Fin.sum_univ_two,h₀,along]
  · refine ⟨0,v 0,fun i => ?_⟩
    have h₁ : B (e i) 1 = 0 := h i
    simp [Fin.sum_univ_two,h₁,along]
  · refine ⟨v 1 * 2,v 0 - v 1,fun i => ?_⟩
    have h₂ : 2 - B (e i) 0 - B (e i) 1 = 0 := h i
    have eq : B (e i) 1 = 2 - B (e i) 0 := by omega
    simp [Fin.sum_univ_two,eq,along]
    ring

variable [Fact p.Prime] [Algebra (ZMod p) K] {X : Fin m → E K}

theorem linear_side {S : Finset (Fin m)} {P : Fin m → Fin 2 → ZMod p}
    (no : ¬ Strong P X S) : ∃ x, ∀ y, On P X S y → ∃ a : K, y = a • x := by
  by_cases h : ∃ x, On P X S x ∧ x ≠ 0
  · obtain ⟨x,hx,nx⟩ := h
    refine ⟨x,fun y hy => ?_⟩
    by_contra! bad
    exact no ⟨x,y,⟨nx,bad⟩,hx,hy⟩
  · exact ⟨0,fun y hy => ⟨0,by rw [zero_smul]; exact by_contra fun ny => h ⟨y,hy,ny⟩⟩⟩

theorem weak_rank (hp : 2^1048576 < p) (no : ¬ Strong (reduce p B) X (side B k))
    (e : Fin n → Fin m) (he : ∀ i, e i ∈ side B k)
    (onto : ∀ j ∈ side B k, ∃ i, e i = j)
    {A : Matrix (Fin (t+1)) (Fin n) ℤ} (ht : t ≤ 5)
    (hr : Root (point (reduce p B) X ∘ e) A) : t ≤ 2 := by
  obtain ⟨x,hx⟩ := linear_side no
  let Z (i : Fin n) : Fin 2 → K := ![(along B k (e i) : K),test x (X (e i))]
  have aff (j) : affine Z (A.row j) := by
    obtain ⟨c,u,hu⟩ := hr.2.2 j
    let y (l : Fin 3) := u (Fin.natAdd 2 l)
    let v (l : Fin 2) := u (Fin.castAdd 3 l)
    have eq (i) : (A j i : K) = c + (∑ l, v l * (B (e i) l : K)) + test y (X (e i)) := by
      have hi := hu i
      rw [Fin.sum_univ_add (a:=2) (b:=3)] at hi
      simpa [Matrix.row,point,reduce,v,y,test,add_assoc] using hi
    have hy : On (reduce p B) X (side B k) y := by
      intro f hf hs
      choose l hl using fun i => onto _ (hf i)
      exact ⟨_,read (x:=y) (c:=c) (v:=v) (r:=fun i => (A j (l i) : ZMod p)) f hs
        (fun i => by simpa [reduce,hl] using eq (l i))⟩
    obtain ⟨a,ha⟩ := hx y hy
    obtain ⟨b,d,hd⟩ := along_affine e he v
    refine ⟨c+b,![d,a],fun i => ?_⟩
    have e' : test y (X (e i)) = a * test x (X (e i)) := by
      simp [ha,test,mul_sum,mul_assoc]
    simp [Matrix.row,eq,hd,e',Z,Fin.sum_univ_two]
    ring
  have hi := (root_prime_rows hp hr ht).independent
  have le := (row_count A Z (by simpa [Matrix.map_map] using hi) aff).trans (dim_le Z)
  rw [Fintype.card_fin] at le
  omega

assert_kernel_only along_affine
assert_kernel_only linear_side
assert_kernel_only weak_rank
end Zakharov.Transport.Trio
