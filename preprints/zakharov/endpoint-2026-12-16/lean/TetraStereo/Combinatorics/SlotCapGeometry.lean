import TetraStereo.Combinatorics.SlotCapLocal
import TetraStereo.Combinatorics.TwoSite

/-! # A protected exterior after insertion in dimension four

Use the perturbation argument of LatticeRank in arbitrary dimension.
Reachability of a mixed zero sum through an inserted point would enlarge
its maximal support. Therefore all exterior vertices are protected.
-/
namespace Zakharov.Lattice.SlotCap
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p d : ℕ} {b : Fin d → Row (Fin n)} {S : Finset (Fin n)} {z : Fin d → ℤ}

def diffMatrix (b : Fin d → Row (Fin n)) (S : Finset (Fin n)) (z : Fin d → ℤ) :
    Matrix (Fin d) (Fin n) ℤ :=
  Matrix.of fun j i => if i ∈ S then b j i - z j else 0

theorem dependent [NeZero n] (ho : HollowImage b) (h : Represents b S z) :
    ¬ LinearIndependent ℝ ((diffMatrix b S z).map (Int.castRingHom ℝ)).row := by
  intro hi
  obtain ⟨θ,nn,mem,mass,eq⟩ := h
  let A := (diffMatrix b S z).map (Int.castRingHom ℝ)
  let d (j : Fin d) (i : Fin n) : ℝ := (b j i : ℝ) - z j
  have hspan : Submodule.span ℝ (Set.range A.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_cols,Module.finrank_fintype_fun_eq_card]
    exact hi.rank_matrix
  have hs : (fun j => -∑ i, d j i) ∈ Submodule.span ℝ (Set.range A.col) := by
    rw [hspan]; exact Submodule.mem_top
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hs
  let u (i) := if i ∈ S then a i else 0
  have hu (j) : ∑ i, u i * d j i = -∑ i, d j i := by
    simpa [A,d,u,diffMatrix,Matrix.col,sum_apply,ite_mul,mul_ite] using congrFun ha j
  have ht (j) : ∑ i, θ i * d j i = 0 := by
    simp only [d,mul_sub,sum_sub_distrib,←sum_mul,mass,eq,one_mul,sub_self]
  obtain ⟨i,_,hi'⟩ := univ.exists_max_image (fun i => -a i / θ i) univ_nonempty
  let C := -a i / θ i
  let w (t) := 1 + u t + C * θ t
  have pos (t) : 0 < w t := by
    by_cases e : t ∈ S
    · have le : -a t ≤ C * θ t := (div_le_iff₀ ((mem t).mp e)).mp (hi' t (mem_univ t))
      simp only [w,u,if_pos e]
      linarith
    · have zero := le_antisymm (le_of_not_gt (mt (mem t).mpr e)) (nn t)
      simp [w,u,e,zero]
  have total : 0 < ∑ i, w i := sum_pos (fun i _ => pos i) univ_nonempty
  apply ho (fun i => w i / ∑ t, w t) (fun i => div_pos (pos i) total)
    (by rw [←sum_div,div_self total.ne']) z
  intro j
  have bal : ∑ i, w i * d j i = 0 := by
    simp only [w,add_mul,one_mul,mul_assoc,sum_add_distrib,←mul_sum,ht,hu]
    ring
  simp only [d,mul_sub,sum_sub_distrib,←sum_mul,sub_eq_zero] at bal
  simp only [div_mul_eq_mul_div,←sum_div,bal]
  exact mul_div_cancel_left₀ _ total.ne'

theorem normal [NeZero n] [Fact p.Prime] (ho : HollowImage b) (h : Represents b S z) :
    ∃ u : Fin d → ZMod p, (∃ k, u k ≠ 0) ∧
      ∀ i ∈ S, ∑ j, u j * (b j i : ZMod p) = ∑ j, u j * (z j : ZMod p) := by
  let A := diffMatrix b S z
  have dep : ¬LinearIndependent (ZMod p) (A.map (Int.castRingHom (ZMod p))).row := by
    intro hi
    obtain ⟨c,_,hc⟩ := ShortMinors.exists_minor _ hi
    apply dependent ho h
    apply ShortMinors.independent_of_minor _ c
    have cast (K : Type) [Field K] : ((A.submatrix id c).det : K) =
        ((A.map (Int.castRingHom K)).submatrix id c).det :=
      (Int.castRingHom K).map_det _
    change ((A.map (Int.castRingHom ℝ)).submatrix id c).det ≠ 0
    rw [←cast] at hc ⊢
    exact fun he => hc (by rw [Int.cast_eq_zero.mp he, Int.cast_zero])
  rw [Fintype.linearIndependent_iff] at dep
  push_neg at dep
  obtain ⟨u,hu,k,hk⟩ := dep
  refine ⟨u,⟨k,hk⟩,fun i hi => ?_⟩
  simpa [A,diffMatrix,sum_apply,Matrix.row,hi,mul_sub,sum_sub_distrib,sub_eq_zero]
    using congrFun hu i

section

variable {B : Fin 4 → Row (Fin n)} {q : Fin 4 → ℤ}
def extend (v : Fin n → Space p 4) (q : Space p 4) (i : Option (Fin n)) :=
  i.elim q v

theorem outside [Fact p.Prime] (peak : Peak B S) (rep : Represents B S q)
    (hv : Hollow p (reduce p (fun i j => B j i))) {i : Fin n} (hi : i ∉ S) :
    Safe4 (extend (reduce p (fun i j => B j i)) (fun j => (q j : ZMod p))) (some i) := by
  intro a ha s hs t
  by_cases hit : ∃ u, a u = none
  · obtain ⟨θ,nn,mem,tot,eq⟩ := rep
    obtain ⟨w,nw,pos,mass,int⟩ := ShortTarget.multiplicities a (Fact.out : p.Prime).pos
    have hp := (pos none).mpr hit
    have hp' := (pos (some i)).mpr ⟨s,hs⟩
    let f (k) := w (some k) + w none * θ k
    have nnf (k) : 0 ≤ f k := add_nonneg (nw _) (mul_nonneg hp.le (nn _))
    let T := univ.filter (fun k => 0 < f k)
    have inc : S ⊆ T := fun k hk =>
      mem_filter.mpr ⟨mem_univ _,add_pos_of_nonneg_of_pos (nw _) (mul_pos hp ((mem k).mp hk))⟩
    have hT : i ∈ T := mem_filter.mpr ⟨mem_univ _,
      add_pos_of_pos_of_nonneg hp' (mul_nonneg hp.le (nn _))⟩
    exfalso
    apply hi
    suffices T = S by rwa [← this]
    apply peak.2 T inc
    have vals (j : Fin 4) : ∃ k : ℤ, ∑ i, f i * (B j i : ℝ) = (k : ℝ) := by
      let r (x : Option (Fin n)) := x.elim (q j) (B j)
      have div : (p:ℤ) ∣ ∑ i, r (a i) := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        rw [Int.cast_sum]
        have e (x : Option (Fin n)) : (r x : ZMod p) =
            extend (reduce p (fun i l => B l i)) (fun l => (q l : ZMod p)) x j := by
          cases x <;> rfl
        simpa only [e,sum_apply,Pi.zero_apply] using congrFun ha j
      obtain ⟨k,hk⟩ := int r div
      refine ⟨k,?_⟩
      rw [Fintype.sum_option] at hk
      simp only [f,add_mul,mul_assoc,sum_add_distrib,←mul_sum,eq]
      exact (add_comm _ _).trans hk
    choose y hy using vals
    refine ⟨y,f,nnf,fun k => by simp [T],?_,hy⟩
    rw [Fintype.sum_option] at mass
    simp only [f,sum_add_distrib,←mul_sum,tot,mul_one,add_comm _ (w none),mass]
  · push_neg at hit
    have all (j) : ∃ x, a j = some x := Option.ne_none_iff_exists'.mp (hit j)
    choose g hg using all
    simp only [hg,extend,Option.elim] at ha
    rw [hg] at hs
    rw [hg,hv g ha t s,hs]

theorem fresh (hu : UnitConfig (fun i j => B j i)) (peak : Peak B S)
    (rep : Represents B S q) (hs : 1 < S.card) (i : Fin n) : (fun j => B j i) ≠ q := by
  intro eq
  have hi : i ∈ S := by
    have vi : Represents B {i} q := by
      rw [← eq]
      refine ⟨fun j => if j = i then 1 else 0,?_,?_,?_,?_⟩
      · intro j; by_cases h : j = i <;> simp [h]
      · intro j; by_cases h : j = i <;> simp [h]
      · simp
      · intro j; simp
    have e := peak.2 _ subset_union_left (rep.midpoint vi rfl)
    rw [← e]
    simp
  let t : ↥S := ⟨i,hi⟩
  have e : (fun j => B j t.val) = q := eq
  obtain ⟨θ,nn,mem,tot,eq⟩ := rep
  letI : Nontrivial ↥S := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  let X : Configuration ↥S 4 := fun i j => B j i.val
  have hu : UnitConfig X := unit_reindex hu (Function.Embedding.subtype (· ∈ S))
  obtain ⟨_,_,A,_,hf,ht⟩ := Short.rational_test hu le_rfl
  have zero (i) (hi : i ∉ S) : θ i = 0 :=
    le_antisymm (le_of_not_gt (mt (mem i).mpr hi)) (nn i)
  have mass : ∑ i : ↥S, θ i.val = 1 := (on_support _ θ zero).trans tot
  have bal (l) : ∑ i : ↥S, θ i.val * (X i l : ℝ) = (X t l : ℝ) := by
    refine (on_support S (fun i => θ i * (B l i : ℝ)) (fun i hi => by simp [zero i hi])).trans ?_
    rw [eq, ← e]
  apply ht
  refine ⟨fun i => θ i.val,fun i => (mem i.val).mp i.property,mass,?_⟩
  intro r hr
  obtain ⟨c,u,he⟩ := ShortTarget.affine_span (A.map (Int.castRingHom ℚ))
    (fun i j => (X i j : ℚ)) hf _ hr
  have real_eq (i) : (r i : ℝ) = (c : ℝ) + ∑ j, (u j : ℝ) * X i j := by
    simpa using congrArg (fun v : ℚ => (v : ℝ)) (he i)
  refine ⟨r t,?_⟩
  simp only [real_eq, mul_add,sum_add_distrib,←sum_mul,mass,one_mul,mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm (θ _),←mul_sum,bal]

end

assert_kernel_only normal
assert_kernel_only outside
assert_kernel_only fresh
#print axioms Zakharov.Lattice.SlotCap.fresh
end Zakharov.Lattice.SlotCap
