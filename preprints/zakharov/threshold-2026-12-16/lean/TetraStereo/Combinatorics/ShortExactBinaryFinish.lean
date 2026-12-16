import TetraStereo.Combinatorics.ShortExactLayerBound
import TetraStereo.Combinatorics.ShortExactPinned
import TetraStereo.Combinatorics.ShortExactGetBinary

/-!
# Closing the weak side of the triangular chart

Retain the three-valued side parameter when growing a short root.
The same integer test is terminal over the auxiliary prime. Move the
binary reading back to the original indexing and apply the common
projection to all three sides.
-/
namespace Zakharov.Transport.Trio
open Finset Last Specialize.Triple EmptySimplexPacking
variable {m n p q : ℕ} {K : Type} [Field K] {B : Configuration (Fin m) 2} {k : Fin 3}

private theorem side_filter (e : Fin n ↪ Fin m) (he : ∀ i, e i ∈ side B k)
    (onto : ∀ j ∈ side B k, ∃ i, e i = j) (P : Fin m → Prop) [DecidablePred P] :
    (univ.filter (fun i => P (e i))).card = ((side B k).filter P).card := by
  apply card_bij (fun i _ => e i)
  · exact fun i hi => mem_filter.mpr ⟨he i,(mem_filter.mp hi).2⟩
  · exact fun _ _ _ _ h => e.injective h
  · intro j hj
    obtain ⟨hs,hp⟩ := mem_filter.mp hj
    obtain ⟨i,rfl⟩ := onto _ hs
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hp⟩,rfl⟩

private theorem endpoints (ht : Family.Plane.Triangle (fun i => B i 0) (fun i => B i 1))
    (k : Fin 3) : (∃ i ∈ side B k, along B k i = 0) ∧
      ∃ i ∈ side B k, along B k i = 2 := by
  obtain ⟨_,⟨i,ix,iy⟩,⟨j,jx,jy⟩,⟨l,lx,ly⟩⟩ := ht
  fin_cases k
  · exact ⟨⟨i,by simp [side,levels,ix],iy⟩,⟨l,by simp [side,levels,lx],ly⟩⟩
  · exact ⟨⟨i,by simp [side,levels,iy],ix⟩,⟨j,by simp [side,levels,jy],jx⟩⟩
  · exact ⟨⟨l,by simp [side,levels,lx,ly],lx⟩,⟨j,by simp [side,levels,jx,jy],jx⟩⟩

variable [Fact p.Prime] [Fact q.Prime] [Algebra (ZMod p) K] [Finite K]
    {X : Fin m → E K} {Y : Fin m → E (ZMod q)}

private theorem restore (hp : 2^1048576 < p) (hq : 2^1048576 < q) (hi : m ≤ 126)
    (ht : Family.Plane.Triangle (fun i => B i 0) (fun i => B i 1))
    (hx : Readout p (point (reduce p B) X)) (hy : Hollow q (point (reduce q B) Y))
    (tr : RowsTransfer (point (reduce p B) X) (point (reduce q B) Y)) (small : SmallSide B k)
    (e : Fin n ↪ Fin m) (he : ∀ i, e i ∈ side B k)
    (onto : ∀ j ∈ side B k, ∃ i, e i = j) (r : Row (Fin n))
    (bit : ∀ i, r i = 0 ∨ r i = 1) (af : Short.affine (point (reduce p B) X ∘ e) r)
    (cap : ∀ a t : ℤ, (univ.filter (fun i => r i = a ∧ along B k (e i) = t)).card ≤ 4) :
    m ≤ weak p 5 := by
  let R := Function.extend e r 0
  have eq (i) : R (e i) = r i := e.injective.extend_apply r 0 i
  refine binary_bound hp hq hi ht hx hy tr small R ?_ ?_ ?_
  · intro j hj
    obtain ⟨i,rfl⟩ := onto _ hj
    rw [eq]
    exact bit i
  · obtain ⟨c,v,hv⟩ := af
    refine ⟨c,v,?_⟩
    rintro ⟨j,hj⟩
    obtain ⟨i,rfl⟩ := onto _ hj
    simpa only [Function.comp_apply,eq] using hv i
  · intro a t
    rw [← side_filter e he onto]
    simpa only [eq] using cap a t

theorem finish (hp : 2^1048576 < p) (hq : 2^1048576 < q) (hi : m ≤ 126)
    (ht : Family.Plane.Triangle (fun i => B i 0) (fun i => B i 1))
    (hx : Readout p (point (reduce p B) X)) (hy : Hollow q (point (reduce q B) Y))
    (tr : RowsTransfer (point (reduce p B) X) (point (reduce q B) Y))
    (no : ¬ Strong (reduce p B) X (side B k)) (small : SmallSide B k) :
    m ≤ weak p 5 := by
  let S := side B k
  let e : Fin S.card ↪ Fin m := S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have he (i) : e i ∈ side B k := (S.equivFin.symm i).property
  have onto (j) (hj : j ∈ side B k) : ∃ i, e i = j :=
    ⟨S.equivFin ⟨j,hj⟩,by simp [e]⟩
  let x (i) := along B k (e i)
  have count (a : ℤ) : #(univ.filter fun i => x i = a) = (block B k a).card :=
    side_filter e he onto (fun i => along B k i = a)
  obtain ⟨⟨u,hu,h₀⟩,⟨v,hv,h₂⟩⟩ := endpoints ht k
  obtain ⟨i,rfl⟩ := onto _ hu
  obtain ⟨j,rfl⟩ := onto _ hv
  obtain ⟨l,hl⟩ := card_pos.mp (show 0 < #(univ.filter fun i => x i = 1) from by
    rw [count]
    exact lt_of_lt_of_le (by decide : 0 < 8) small.2.2.1)
  have lo (a) : 0 ≤ x a ∧ x a ≤ 2 := by
    have := ht.1 (e a)
    dsimp only at this
    unfold x along
    clear hp hq
    split <;> omega
  have af : Short.affine (point (reduce p B) X ∘ e) x := by
    let d : Fin 2 := if k = 0 then 1 else 0
    refine ⟨0,fun j => if j = Fin.castAdd 3 d then 1 else 0,fun a => ?_⟩
    simp [ite_mul,point,reduce]
    by_cases hk : k = 0 <;> simp [x,d,along,hk]
  have size : S.card ≤ 126 := (card_le_univ S).trans (by simpa using hi)
  obtain ⟨t,ht',A,hr,xm⟩ := pin hp (le_trans (by decide : 2 ≤ 17) small.1) size
    (hx.restrict e) x af (fun a => by have := lo a; clear hp hq; omega) i j h₀ h₂
  have low := weak_rank hp no e he onto ht' hr
  obtain ⟨Z,hz,incl⟩ := cut e he hy
  have root : Root Z A := ⟨hr.1,hr.2.1,fun r =>
    incl.affine (f:=id) (tr _ e _ (short_row_bound hr.1 ht' r) (hr.2.2 r))⟩
  obtain ⟨r,mem,bit,cap⟩ := get_binary hq hz root low x xm lo
    ⟨i,h₀⟩ ⟨l,(mem_filter.mp hl).2⟩ ⟨j,h₂⟩ (fun mid => by
      rw [count] at mid
      obtain ⟨left,_,right,_⟩ := small.2.2.2.2 mid
      exact ⟨(count 0).trans left |>.ge,(count 2).trans right |>.ge⟩) small.1
  have aff := saturated_extension hr.1 (small_cost_prime hp (ht'.trans (by decide))) hr.2.2
    (r:=r) mem
  exact restore hp hq hi ht hx hy tr small e he onto r bit aff cap

assert_kernel_only finish
#print axioms Zakharov.Transport.Trio.finish
end Zakharov.Transport.Trio
