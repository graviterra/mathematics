import TetraStereo.Combinatorics.TwoSite

/-! # A list of arbitrary length of additional lattice marks

For each mark select a supporting representation. The hypothesis concerns
every maximal support containing that representation. Different marks may
share some or all of their maximal supports.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {F G H : Finset (Fin n)}
  {q r s : Fin 5 → ℤ}
variable {κ : Type} [Fintype κ] {S : Finset (Fin n)} {z : κ → Fin 5 → ℤ}

def Carried (b : Fin 5 → Row (Fin n)) (S : Finset (Fin n)) (q : Fin 5 → ℤ) : Prop :=
  ∃ A, Represents b A q ∧ ∀ T, Peak b T → A ⊆ T → T ⊆ S

def marked (v : Fin n → Space p 5) (z : κ → Fin 5 → ℤ) : Fin n ⊕ κ → Space p 5 :=
  Sum.elim v (fun x => point p (z x))

theorem carried_safe [Fact p.Prime] (hv : Hollow p (cloud p b))
    (keep : ∀ x, Carried b S (z x))
    {i : Fin n} (hi : i ∉ S) : Safe (marked (cloud p b) z) (Sum.inl i) := by
  intro a ha u hu t
  by_cases hit : ∃ x l, a l = Sum.inr x
  · obtain ⟨x,hx⟩ := hit
    choose A hA inc using keep
    choose θ nn mem tot eq using hA
    obtain ⟨w,nw,pos,mass,int⟩ := ShortTarget.multiplicities a (Fact.out : p.Prime).pos
    let f (k) := w (Sum.inl k) + ∑ y, w (Sum.inr y) * θ y k
    have nnf (k) : 0 ≤ f k := add_nonneg (nw _)
      (sum_nonneg (fun y _ => mul_nonneg (nw _) (nn _ _)))
    let T := univ.filter (fun k => 0 < f k)
    have hT : i ∈ T := mem_filter.mpr ⟨mem_univ _,
      add_pos_of_pos_of_nonneg ((pos _).mpr ⟨u,hu⟩)
        (sum_nonneg (fun y _ => mul_nonneg (nw _) (nn _ _)))⟩
    have sub : A x ⊆ T := by
      intro k hk
      refine mem_filter.mpr ⟨mem_univ _,add_pos_of_nonneg_of_pos (nw _) ?_⟩
      have le := single_le_sum (s:=univ) (f:=fun y => w (Sum.inr y) * θ y k)
        (fun y _ => mul_nonneg (nw _) (nn _ _)) (mem_univ x)
      exact lt_of_lt_of_le (mul_pos ((pos _).mpr hx) ((mem x k).mp hk)) le
    have vt : Viable b T := by
      have vals (j : Fin 5) : ∃ k : ℤ, ∑ i, f i * (b j i : ℝ) = (k : ℝ) := by
        let d : Fin n ⊕ κ → ℤ := Sum.elim (b j) (fun y => z y j)
        have div : (p:ℤ) ∣ ∑ i, d (a i) := by
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
          rw [Int.cast_sum]
          have e (l : Fin n ⊕ κ) : (d l : ZMod p) = marked (cloud p b) z l j := by
            cases l <;> rfl
          simpa only [e,sum_apply,Pi.zero_apply] using congrFun ha j
        obtain ⟨k,hk⟩ := int d div
        refine ⟨k,?_⟩
        rw [Fintype.sum_sum_type] at hk
        simp only [f,add_mul,sum_mul,mul_assoc,sum_add_distrib]
        rw [sum_comm (f:=fun i y => w (Sum.inr y) * (θ y i * (b j i : ℝ)))]
        simp only [←mul_sum,eq]
        exact hk
      choose y hy using vals
      refine ⟨y,f,nnf,fun k => by simp [T],?_,hy⟩
      rw [Fintype.sum_sum_type] at mass
      simp only [f,sum_add_distrib]
      rw [sum_comm (f:=fun k y => w (Sum.inr y) * θ y k)]
      simp only [←mul_sum,tot,mul_one,mass]
    obtain ⟨U,hU,subU⟩ := vt.extend
    exact (hi (inc x U (mem_peaks.mp hU) (sub.trans subU) (subU hT))).elim
  · have all (j) : ∃ l, a j = Sum.inl l := by
      cases eq : a j with
      | inl l => exact ⟨l,rfl⟩
      | inr x => exact (hit ⟨x,j,eq⟩).elim
    choose g hg using all
    simp only [hg,marked,Sum.elim_inl] at ha
    rw [hg] at hu
    rw [hg,hv g ha t u,hu]

assert_kernel_only carried_safe
end Zakharov.Lattice
