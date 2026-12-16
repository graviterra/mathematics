import TetraStereo.Combinatorics.ShortExactCapsModelsFacet
import TetraStereo.Combinatorics.GeoApexSides

/-!
# Intrinsic groups on the sloping faces of the pyramid

If a face meets the base, first balance its height to one. Its full
middle segment then allows the horizontal mean to be moved to the
centre without disturbing height. With no base labels we do this on
the middle segment alone.
-/
namespace Zakharov.Transport.Plane
open Finset Cover Ten
open scoped Classical

private theorem balance {ι : Type} [Fintype ι] (w z t : ι → ℝ)
    (pos : ∀ i, 0 < w i) (a b : ι) (za : z a = -1) (zb : z b = 1)
    (ta : t a = 0) (tb : t b = 0) :
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ (∑ i, v i * z i) = 0 ∧
      ∑ i, v i * t i = ∑ i, w i * t i := by
  let d := ∑ i, w i * z i
  let v (i) := w i + (if i = a then max d 0 else 0) + (if i = b then max (-d) 0 else 0)
  have sum (f : ι → ℝ) : ∑ i, v i * f i =
      (∑ i, w i * f i) + max d 0 * f a + max (-d) 0 * f b := by
    simp [v,add_mul,ite_mul,sum_add_distrib]
  refine ⟨v,fun i => ?_,?_,by rw [sum,ta,tb]; ring⟩
  · have := pos i
    unfold v
    split_ifs <;> positivity
  · rw [sum,za,zb]
    change d + _ + _ = 0
    rcases le_total d 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
      ring
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
      ring

variable {m : ℕ} {P : Configuration (Fin m) 3} {S : Finset (Fin m)}

theorem intrinsic_of_centre (w : S → ℝ) (pos : ∀ i, 0 < w i) (c : S)
    (eq : ∀ j, ∑ i : S, w i * ((P i.val j : ℝ) - (P c.val j : ℝ)) = 0) :
    Intrinsic P S := by
  let D := ∑ i, w i
  have hD : 0 < D := sum_pos (fun i _ => pos i) ⟨c,mem_univ _⟩
  have norm : ∑ i, w i / D = 1 := by rw [← sum_div]; exact div_self hD.ne'
  have avg (j) : ∑ i, w i / D * (P i.val j : ℝ) = (P c.val j : ℝ) := by
    have h := eq j
    simp only [mul_sub,sum_sub_distrib,← sum_mul,sub_eq_zero] at h
    simp only [div_mul_eq_mul_div,← sum_div,h]
    exact mul_div_cancel_left₀ _ hD.ne'
  refine ⟨fun i => w i / D,fun i => div_pos (pos i) hD,norm,?_⟩
  rintro r ⟨a,u,hu⟩
  have he (i) : (r i : ℝ) = (a : ℝ) + ∑ j, (u j : ℝ) * (P i.val j : ℝ) := by
    exact_mod_cast hu i
  refine ⟨r c,?_⟩
  simp only [he,mul_add,sum_add_distrib,← sum_mul,norm,one_mul,mul_sum]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [← avg j,mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

noncomputable def slantPart (P : Configuration (Fin m) 3) (k : Fin 3) :=
  univ.filter fun i => slant P k i ∧ (P i 2 = 1 ∨ ∃ j, slant P k j ∧ P j 2 = 0)

theorem slant_intrinsic (top : pop P (site10 2) = 4)
    (occ : Occupied (fun j => pop P (site10 j))) (k : Fin 3) :
    Intrinsic P (slantPart P k) := by
  let U := slantPart P k
  let z (i : U) := (P i.val 2 : ℝ) - 1
  let t (i : U) := (along k (P i.val) : ℝ) - 1
  have seg (s : Fin 3) : ∃ i : U, z i = 0 ∧ t i = (s.val : ℝ) - 1 := by
    obtain ⟨i,h,zi,ti⟩ := middle_segment occ k s
    exact ⟨⟨i,mem_filter.mpr ⟨mem_univ _,h,.inl zi⟩⟩,by simp [z,zi],by simp [t,ti]⟩
  obtain ⟨w,pos,hz⟩ : ∃ w : U → ℝ, (∀ i, 0 < w i) ∧ (∑ i, w i * z i) = 0 := by
    by_cases bot : ∃ j, slant P k j ∧ P j 2 = 0
    · obtain ⟨a,ha,ea⟩ := bot
      obtain ⟨b,eb,hb⟩ := apex_label top
      let l : U := ⟨a,mem_filter.mpr ⟨mem_univ _,ha,.inr ⟨a,ha,ea⟩⟩⟩
      let r : U := ⟨b,mem_filter.mpr ⟨mem_univ _,hb k,.inr ⟨a,ha,ea⟩⟩⟩
      obtain ⟨v,hv,e,_⟩ := balance (fun _ => 1) z (fun _ => 0) (fun _ => one_pos) l r
        (by simp [z,l,ea]) (by norm_num [z,r,eb]) rfl rfl
      exact ⟨v,hv,e⟩
    · refine ⟨fun _ => 1,fun _ => one_pos,sum_eq_zero fun i _ => ?_⟩
      have h := (mem_filter.mp i.property).2.2.resolve_right bot
      simp [z,h]
  obtain ⟨a,za,ta⟩ := seg 0
  obtain ⟨b,zb,tb⟩ := seg 2
  obtain ⟨c,zc,tc⟩ := seg 1
  obtain ⟨v,hv,vt,vz⟩ := balance w t z pos a b (by norm_num at ta; exact ta)
    (by norm_num at tb; exact tb) za zb
  rw [hz] at vz
  have ec : t c = 0 := by norm_num at tc; exact tc
  have hs (i : U) : across k (P i.val) = 0 := (mem_filter.mp i.property).2.1
  refine intrinsic_of_centre v hv c (fun j => ?_)
  have dz (i : U) : (P i.val 2 : ℝ) - P c.val 2 = z i := by unfold z at zc ⊢; linarith
  have dt (i : U) : (along k (P i.val) : ℝ) - along k (P c.val) = t i := by
    unfold t at ec ⊢
    linarith
  have du (i : U) : (across k (P i.val) : ℝ) - across k (P c.val) = 0 := by simp [hs]
  fin_cases k <;> fin_cases j
  · simp [across] at hs
    simp [hs]
  · simpa [along,← dt] using vt
  · simpa [← dz] using vz
  · simpa [along,← dt] using vt
  · simp [across] at hs
    simp [hs]
  · simpa [← dz] using vz
  · simpa [along,← dt] using vt
  · have h (i : U) : (P i.val 1 : ℝ) - P c.val 1 = -t i - 2 * z i := by
      have eq := du i
      have ht := dt i
      simp [across,along] at eq ht
      linarith [dz i]
    change ∑ i : U, v i * ((P i.val 1 : ℝ) - P c.val 1) = 0
    simp only [h,mul_sub,mul_neg,mul_left_comm (v _) 2,sum_sub_distrib,sum_neg_distrib,
      ← mul_sum,vt,vz]
    ring
  · simpa [← dz] using vz

assert_kernel_only intrinsic_of_centre
assert_kernel_only slant_intrinsic
end Zakharov.Transport.Plane
