import TetraStereo.Combinatorics.ShortExactCapsModels
import TetraStereo.Combinatorics.ShortExactGroupsResult
import TetraStereo.Combinatorics.ShortExactEighteen

/-!
# Forced supports bound the entire face containing them

On a fixed plane, every residual direction of a short row restricts
to a direction on any forced subgroup. This leaves at most one
independent transverse direction for the whole plane.
-/
namespace Zakharov.Transport.Plane
open Finset Last Short ShortDimension EmptySimplexPacking
open scoped Classical

variable {m n p q t : ℕ} {K : Type} [Field K]
    {P : Configuration (Fin m) 3} {S T : Finset (Fin m)}

/-- An integral parametrization by two scalar rows on the specified labels. -/
def InPlane (P : Configuration (Fin m) 3) (S : Finset (Fin m)) : Prop :=
  ∃ B : Configuration (Fin m) 2, ∀ j, ∃ c : ℤ, ∃ a : Fin 2 → ℤ,
    ∀ i ∈ S, P i j = c + ∑ l, a l * B i l

private theorem compress {B : Configuration (Fin m) 2}
    (eq : ∀ j, ∃ c : ℤ, ∃ a : Fin 2 → ℤ, ∀ i ∈ S, P i j = c + ∑ l, a l * B i l)
    (v : Fin 3 → K) :
    ∃ d : K, ∃ b : Fin 2 → K, ∀ i ∈ S,
      ∑ j, v j * (P i j : K) = d + ∑ l, b l * (B i l : K) := by
  choose c a h using eq
  refine ⟨∑ j, v j * c j,fun l => ∑ j, v j * a j l,fun i hi => ?_⟩
  simp only [h _ i hi,Int.cast_add,Int.cast_sum,Int.cast_mul,mul_add,sum_add_distrib,
    sum_mul,mul_sum,mul_assoc]
  rw [sum_comm (f:=fun j l => v j * ((a j l : K) * B i l))]

private theorem proportional_pair {u v : Fin 2 → K} (nu : u ≠ 0) (hz : wedge u v = 0) :
    ∃ a : K, ∀ x, pair v x = a * pair u x := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp nu
  change u j ≠ 0 at hj
  refine ⟨v j / u j,fun x => ?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff hj]
  unfold wedge at hz
  unfold pair
  fin_cases j
  · change _ * u 0 = v 0 * _
    linear_combination x 1 * hz
  · change _ * u 1 = v 1 * _
    linear_combination - x 0 * hz

variable [Fact p.Prime] [Algebra (ZMod p) K] [Fact q.Prime]
    {X : Fin m → Fin 2 → K} {Y : Fin m → Fin 2 → ZMod q} {u : Fin 2 → K}

theorem Forced.plane_rank (hu : Forced (reduce p P) X T u) (nu : u ≠ 0) (sub : T ⊆ S)
    (hp : 2^1048576 < p) (face : InPlane P S)
    (e : Fin n → Fin m) (he : ∀ i, e i ∈ S) (onto : ∀ j ∈ S, ∃ i, e i = j)
    {A : Matrix (Fin (t+1)) (Fin n) ℤ} (ht : t ≤ 5)
    (hr : Root (point (reduce p P) X ∘ e) A) : t ≤ 3 := by
  obtain ⟨B,eq⟩ := face
  let Z (i : Fin n) := Fin.cons (α:=fun _ : Fin 3 => K) (pair u (X (e i)))
    (fun j => (B (e i) j : K))
  have aff (j) : affine Z (A.row j) := by
    obtain ⟨c,w,hw⟩ := hr.2.2 j
    let y (l : Fin 2) := w (Fin.natAdd 3 l)
    let v (l : Fin 3) := w (Fin.castAdd 2 l)
    have val (i) : (A j i : K) = c + (∑ l, v l * (P (e i) l : K)) + pair y (X (e i)) := by
      have h := hw i
      rw [Fin.sum_univ_add (a:=3) (b:=2)] at h
      simpa [Matrix.row,point,reduce,v,y,pair,Fin.sum_univ_two,add_assoc] using h
    have hy : On (reduce p P) X T y := by
      intro f hf hz
      choose l hl using fun i => onto _ (sub (hf i))
      have h := Ray.read_sum (x:=fun i => pair y (X i)) (a:=1) (c:=c) (v:=v)
        (r:=fun i => (A j (l i) : ZMod p)) hz (fun i => by
          simpa [reduce,hl] using val (l i))
      rw [one_mul,pair_sum] at h
      exact ⟨_,h.symm⟩
    obtain ⟨a,ha⟩ := proportional_pair nu (hu.2 y hy)
    obtain ⟨d,b,hb⟩ := compress eq v
    refine ⟨c+d,Fin.cons a b,fun i => ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Matrix.row,val,hb _ (he i),ha,Z,Fin.cons_zero,Fin.cons_succ]
    ac_rfl
  have hi := (root_prime_rows hp hr ht).independent
  have le := (row_count A Z (by simpa [Matrix.map_map] using hi) aff).trans (dim_le Z)
  rw [Fintype.card_fin] at le
  omega

theorem InPlane.cut (face : InPlane P S) (e : Fin n ↪ Fin m) (he : ∀ i, e i ∈ S)
    (hy : Hollow q (point (reduce q P) Y)) :
    ∃ Z : Fin n → Fin 4 → ZMod q, Hollow q Z ∧ Carries (point (reduce q P) Y ∘ e) Z := by
  obtain ⟨B,eq⟩ := face
  let Z (i : Fin n) : Fin 4 → ZMod q := Fin.append (reduce q B (e i)) (Y (e i))
  have h : Carries (point (reduce q P) Y ∘ e) Z := by
    rintro _ ⟨⟨a,w⟩,rfl⟩
    let x (l : Fin 2) := w (Fin.natAdd 3 l)
    let v (l : Fin 3) := w (Fin.castAdd 2 l)
    obtain ⟨d,b,hb⟩ := compress eq v
    refine ⟨(a+d,Fin.append b x),?_⟩
    funext i
    change a + d + (∑ l : Fin 4, Fin.append b x l * Z i l) =
      a + ∑ j, w j * point (reduce q P) Y (e i) j
    rw [Fin.sum_univ_add (a:=2) (b:=2),Fin.sum_univ_add (a:=3) (b:=2)]
    simp only [point,reduce,Z,Fin.append_left,Fin.append_right,map_intCast]
    change a+d + (_ + _) =
      a + ((∑ j, v j * (P (e i) j : ZMod q)) + ∑ j, x j * Y (e i) j)
    rw [hb _ (he i)]
    simp only [x]
    ac_rfl
  exact ⟨Z,h.hollow hy,h⟩

theorem Forced.plane_root (hu : Forced (reduce p P) X T u) (nu : u ≠ 0) (sub : T ⊆ S)
    (hp : 2^1048576 < p) (hq : 2^1048576 < q) (hi : m ≤ 126) (face : InPlane P S)
    (hx : Readout p (point (reduce p P) X)) (hy : Hollow q (point (reduce q P) Y))
    (tr : RowsTransfer (point (reduce p P) X) (point (reduce q P) Y))
    (big : 18 < S.card) :
    ∃ Z : Fin S.card → Fin 4 → ZMod q, ∃ A : Matrix (Fin (3+1)) (Fin S.card) ℤ,
      Hollow q Z ∧ Root Z A := by
  let e : Fin S.card ↪ Fin m := S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have he (i) : e i ∈ S := (S.equivFin.symm i).property
  have onto (j) (hj : j ∈ S) : ∃ i, e i = j := ⟨S.equivFin ⟨j,hj⟩,by simp [e]⟩
  have size : S.card ≤ 126 := (card_le_univ S).trans (by simpa using hi)
  obtain ⟨t,ht,A,hr⟩ := local_root hp ((by decide : 2 ≤ 18).trans big.le) size (hx.restrict e)
  have le := hu.plane_rank nu sub hp face e he onto ht hr
  obtain ⟨Z,hz,h⟩ := face.cut e he hy
  have root : Root Z A := ⟨hr.1,hr.2.1,fun j =>
    h.affine (f:=id) (tr _ e _ (short_row_bound hr.1 ht j) (hr.2.2 j))⟩
  have eq : t = 3 := by
    by_contra ne
    exact big.not_ge (planar_eighteen hq hz root (by clear hp hq; omega))
  subst t
  exact ⟨Z,A,hz,root⟩

assert_kernel_only Forced.plane_rank
assert_kernel_only InPlane.cut
assert_kernel_only Forced.plane_root
#print axioms Zakharov.Transport.Plane.Forced.plane_root
end Zakharov.Transport.Plane
