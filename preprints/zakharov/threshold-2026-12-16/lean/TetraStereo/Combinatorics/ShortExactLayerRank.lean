import TetraStereo.Combinatorics.ShortExactLayerFrame
import TetraStereo.Combinatorics.ShortExactSide

/-!
# Short roots and transverse directions on a side

A selected row of the root has a transverse direction on every
label set covered by the chart. If these directions lie in a plane,
the rank modulo constants is at most three. On a binary layer, a
single direction already fixed by the layer gives rank at most one.
-/
namespace Zakharov.Transport.Trio
open Finset Specialize.Triple ShortDimension Last Short
variable {m n t p : ℕ} {K : Type} [Field K] [Fact p.Prime] [Algebra (ZMod p) K]
    {B : Configuration (Fin m) 2} {k : Fin 3} {X : Fin m → E K}
    {S : Finset (Fin m)} {A : Matrix (Fin (t+1)) (Fin n) ℤ}

theorem row_direction (e : Fin n → Fin m) (he : ∀ i, e i ∈ side B k)
    (onto : ∀ j ∈ S, ∃ i, e i = j) {r : Row (Fin n)}
    (hr : affine (point (reduce p B) X ∘ e) r) :
    ∃ a b : K, ∃ y, On (reduce p B) X S y ∧
      ∀ i, (r i : K) = a + b * (along B k (e i) : K) + test y (X (e i)) := by
  obtain ⟨c,u,hu⟩ := hr
  let y (l : Fin 3) := u (Fin.natAdd 2 l)
  let v (l : Fin 2) := u (Fin.castAdd 3 l)
  have eq (i) : (r i : K) = c + (∑ l, v l * (B (e i) l : K)) + test y (X (e i)) := by
    have hi := hu i
    rw [Fin.sum_univ_add (a:=2) (b:=3)] at hi
    simpa [point,reduce,v,y,test,add_assoc] using hi
  obtain ⟨a,b,hb⟩ := along_affine e he v
  refine ⟨c+a,b,y,?_,fun i => by rw [eq,hb,← add_assoc c]⟩
  intro f hf hs
  choose l hl using fun i => onto _ (hf i)
  exact ⟨_,read (x:=y) (c:=c) (v:=v) (r:=fun i => (r (l i) : ZMod p)) f hs
    (fun i => by simpa [reduce,hl] using eq (l i))⟩

theorem full_rank [Finite K] (hp : 2^1048576 < p) (no : ¬ Full (reduce p B) X (side B k))
    (e : Fin n → Fin m) (he : ∀ i, e i ∈ side B k)
    (onto : ∀ j ∈ side B k, ∃ i, e i = j) (ht : t ≤ 5)
    (hr : Root (point (reduce p B) X ∘ e) A) : t ≤ 3 := by
  by_cases hs : Strong (reduce p B) X (side B k)
  · obtain ⟨x,y,hi,hx,hy⟩ := hs
    let Z (i : Fin n) : Fin 3 → K :=
      ![(along B k (e i) : K),test x (X (e i)),test y (X (e i))]
    have aff (j) : affine Z (A.row j) := by
      obtain ⟨a,b,z,hz,eq⟩ := row_direction e he onto (hr.2.2 j)
      have h : Pair x y z := by
        by_contra out
        exact no ⟨x,y,z,extend_pair hi out,hx,hy,hz⟩
      obtain ⟨r,s,rfl⟩ := h
      refine ⟨a,![b,r,s],fun i => ?_⟩
      rw [eq,combine]
      simp [Z,Fin.sum_univ_three,add_assoc]
    have ind := (root_prime_rows hp hr ht).independent
    have le := (row_count A Z (by simpa [Matrix.map_map] using ind) aff).trans (dim_le Z)
    rw [Fintype.card_fin] at le
    omega
  · exact (weak_rank hp hs e he onto ht hr).trans (by decide)

theorem layer_direction (hp : 2^1048576 < p)
    (e : Fin n → Fin m) (he : ∀ i, e i ∈ side B k)
    (onto : ∀ j ∈ S, ∃ i, e i = j) (ht : t ≤ 5) (high : 2 ≤ t)
    (hr : Root (point (reduce p B) X ∘ e) A)
    {d : E K} (nd : d ≠ 0) {c b : K}
    (fixed : ∀ i, test d (X (e i)) = c + b * (along B k (e i) : K)) :
    ∃ x, Indep d x ∧ On (reduce p B) X S x := by
  by_contra no
  let Z (i : Fin n) : Fin 1 → K := fun _ => (along B k (e i) : K)
  have aff (j) : affine Z (A.row j) := by
    obtain ⟨u,v,x,hx,eq⟩ := row_direction e he onto (hr.2.2 j)
    obtain ⟨l,rfl⟩ : ∃ l : K, x = l • d := by
      by_contra! out
      exact no ⟨x,⟨nd,out⟩,hx⟩
    refine ⟨u+l*c,fun _ => v+l*b,fun i => ?_⟩
    have h : test (l • d) (X (e i)) = l * test d (X (e i)) := by
      simp [test,mul_sum,mul_assoc]
    rw [eq,h,fixed,Fin.sum_univ_one]
    unfold Z
    ring
  have ind := (root_prime_rows hp hr ht).independent
  have le := (row_count A Z (by simpa [Matrix.map_map] using ind) aff).trans (dim_le Z)
  rw [Fintype.card_fin] at le
  omega

assert_kernel_only row_direction
assert_kernel_only full_rank
assert_kernel_only layer_direction
end Zakharov.Transport.Trio
