import TetraStereo.Combinatorics.TwoSite

/-! # Localization for a pair of marks -/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {F G H : Finset (Fin n)}
  {q r s : Fin 5 → ℤ}

def pairCloud (v : Fin n → Space p 5) (a d : Space p 5) (i : Option (Option (Fin n))) :=
  i.elim a (extend v d)

variable [Fact p.Prime]

theorem pair_safe (hq : Site b F q) (hr : Site b G r) (hv : Hollow p (cloud p b))
    {i : Fin n} (hi : i ∉ F ∪ G) :
    Safe (pairCloud (cloud p b) (point p q) (point p r)) (some (some i)) := by
  intro a ha u hu t
  by_cases hit : (∃ l, a l = none) ∨ (∃ l, a l = some none)
  · obtain ⟨A,⟨θ,nn,mem,tot,eq⟩,_,_,inc⟩ := hq.source
    obtain ⟨B,⟨φ,nφ,mφ,tφ,eφ⟩,_,_,inc'⟩ := hr.source
    obtain ⟨w,nw,pos,mass,int⟩ := ShortTarget.multiplicities a (Fact.out : p.Prime).pos
    let f (k) := w (some (some k)) + (w none * θ k + w (some none) * φ k)
    have nnf (k) : 0 ≤ f k :=
      add_nonneg (nw _) (add_nonneg (mul_nonneg (nw _) (nn _)) (mul_nonneg (nw _) (nφ _)))
    let T := univ.filter (fun k => 0 < f k)
    have hT : i ∈ T := mem_filter.mpr ⟨mem_univ _,
      add_pos_of_pos_of_nonneg ((pos _).mpr ⟨u,hu⟩)
        (add_nonneg (mul_nonneg (nw _) (nn _)) (mul_nonneg (nw _) (nφ _)))⟩
    exfalso
    apply hi
    have vt : Viable b T := by
      have vals (j : Fin 5) : ∃ k : ℤ, ∑ i, f i * (b j i : ℝ) = (k : ℝ) := by
        let d (x : Option (Option (Fin n))) := x.elim (q j) (fun l => l.elim (r j) (b j))
        have div : (p:ℤ) ∣ ∑ i, d (a i) := by
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
          rw [Int.cast_sum]
          have e (x : Option (Option (Fin n))) : (d x : ZMod p) =
              pairCloud (cloud p b) (point p q) (point p r) x j := by
            rcases x with _|(_|l) <;> rfl
          simpa only [e,sum_apply,Pi.zero_apply] using congrFun ha j
        obtain ⟨k,hk⟩ := int d div
        refine ⟨k,?_⟩
        rw [Fintype.sum_option,Fintype.sum_option] at hk
        simp only [f,add_mul,mul_assoc,sum_add_distrib,←mul_sum,eq,eφ]
        convert hk using 1
        simp only [d,Option.elim]
        ac_rfl
      choose y hy using vals
      refine ⟨y,f,nnf,fun k => by simp [T],?_,hy⟩
      rw [Fintype.sum_option,Fintype.sum_option] at mass
      simp only [f,sum_add_distrib,←mul_sum,tot,tφ,mul_one]
      convert mass using 1
      ac_rfl
    rcases hit with left | right
    · apply mem_union_left
      refine inc T vt ?_ hT
      intro k hk
      exact mem_filter.mpr ⟨mem_univ _, add_pos_of_nonneg_of_pos (nw _)
        (add_pos_of_pos_of_nonneg (mul_pos ((pos _).mpr left) ((mem k).mp hk))
          (mul_nonneg (nw _) (nφ _)))⟩
    · apply mem_union_right
      refine inc' T vt ?_ hT
      intro k hk
      exact mem_filter.mpr ⟨mem_univ _, add_pos_of_nonneg_of_pos (nw _)
        (add_pos_of_nonneg_of_pos (mul_nonneg (nw _) (nn _))
          (mul_pos ((pos _).mpr right) ((mφ k).mp hk)))⟩
  · push_neg at hit
    have all (j) : ∃ x, a j = some (some x) := by
      obtain ⟨l,hl⟩ := Option.ne_none_iff_exists'.mp (hit.1 j)
      obtain ⟨k,hk⟩ := Option.ne_none_iff_exists'.mp (show l ≠ none from
        fun e => hit.2 j (hl.trans (congrArg some e)))
      exact ⟨k,by rw [hl,hk]⟩
    choose g hg using all
    simp only [hg,pairCloud,extend,Option.elim] at ha
    rw [hg] at hu
    rw [hg,hv g ha t u,hu]

assert_kernel_only pair_safe
end Zakharov.Lattice
