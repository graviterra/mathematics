import TetraStereo.Combinatorics.GeoMidSlice

/-!
# A narrow middle section gives a hollow projection

A height-one average has to lie strictly inside any supporting strip.
The minimum on the bottom layer gives the lower supporting plane.
The maximum gives the upper supporting plane. These two planes may
have different slopes.
-/
namespace Zakharov.Slice
open Family Finset
variable {n : ℕ} {b : Fin 3 → Row (Fin n)} {w z : Row (Fin n)}

private theorem positive_cut (hf : Full ![z,w]) (θ : Fin n → ℝ) (pos : ∀ i, 0 < θ i)
    (tot : ∑ i, θ i = 1) (p q : ℤ) (hz : ∑ i, θ i * (z i : ℝ) = p)
    (hw : ∑ i, θ i * (w i : ℝ) = q)
    (a d e : ℤ) (ne : d ≠ 0 ∨ e ≠ 0) (h : ∀ i, 0 ≤ a + d*z i + e*w i) :
    0 < a + d*p + e*q := by
  have hit : ∃ i, 0 < a + d*z i + e*w i := by
    by_contra! neg
    have res := hf a ![d,e] fun i => by
      simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,← add_assoc]
      exact le_antisymm (neg i) (h i)
    exact ne.elim (fun nd => nd (res.2 0)) (fun ne => ne (res.2 1))
  obtain ⟨i,hi⟩ := hit
  have pe : 0 < ∑ j, θ j * ((a:ℝ) + d*z j + e*w j) := by
    refine sum_pos' (fun j _ => mul_nonneg (pos j).le ?_) ⟨i,mem_univ _,mul_pos (pos i) ?_⟩
    · exact_mod_cast h j
    · exact_mod_cast hi
  simp only [mul_add,sum_add_distrib,← sum_mul,mul_left_comm (θ _) (d:ℝ),
    mul_left_comm (θ _) (e:ℝ),←mul_sum,hz,hw,tot,one_mul] at pe
  exact_mod_cast pe

theorem strip_hollow (hf : Full ![z,w]) (range : ∀ i, 0 ≤ z i ∧ z i ≤ 2)
    {o : Fin n} (ho : z o = 0)
    (bounds : ∀ i j, z i + z j = 2 → 0 ≤ w i + w j ∧ w i + w j ≤ 2) :
    HollowImage ![z,w] := by
  intro θ pos tot p avg
  have cut := positive_cut hf θ pos tot (p 0) (p 1) (avg 0) (avg 1)
  have lo := cut 0 1 0 (by decide) (fun i => by have := range i; omega)
  have hi := cut 2 (-1) 0 (by decide) (fun i => by have := range i; omega)
  have hp : p 0 = 1 := by omega
  let L := univ.filter fun i => z i = 0
  have hL : L.Nonempty := ⟨o,mem_filter.mpr ⟨mem_univ _,ho⟩⟩
  obtain ⟨i,hi,small⟩ := L.exists_min_image w hL
  obtain ⟨j,hj,large⟩ := L.exists_max_image w hL
  have zi := (mem_filter.mp hi).2
  have zj := (mem_filter.mp hj).2
  have support (l) :
      0 ≤ -w i + w i * z l + 1*w l ∧
      0 ≤ w j + (1-w j) * z l + (-1)*w l := by
    have := range l
    rcases (show z l = 0 ∨ z l = 1 ∨ z l = 2 by omega) with e|e|e
    · have hl : l ∈ L := mem_filter.mpr ⟨mem_univ _,e⟩
      have := small l hl
      have := large l hl
      rw [e]
      omega
    · have := bounds l l (by omega)
      rw [e]
      omega
    · have := bounds l i (by omega)
      have := bounds l j (by omega)
      rw [e]
      omega
  have q₁ := cut (-w i) (w i) 1 (Or.inr (by decide)) (fun l => (support l).1)
  have q₂ := cut (w j) (1-w j) (-1) (Or.inr (by decide)) (fun l => (support l).2)
  rw [hp] at q₁ q₂
  omega

theorem mid_project (hf : Full b) (range : ∀ i, 0 ≤ b 2 i ∧ b 2 i ≤ 2)
    {o t} (ho : b 2 o = 0) (_ht : b 2 t = 2)
    {w : Row (Fin n)} (form : Plane.Form (b 0) (b 1) w) (ne : ∃ i j, w i ≠ w j)
    (bounds : ∀ i j, b 2 i + b 2 j = 2 → 0 ≤ w i + w j ∧ w i + w j ≤ 2) :
    Projects b := by
  obtain ⟨a,d,c,e⟩ := form
  have free : Full ![b 2,w] := by
    intro C A h
    have rel := hf (C + A 1*c) ![A 1*a,A 1*d,A 0] (by
      intro i
      have hi := h i
      simp [Fin.sum_univ_succ,e] at hi ⊢
      linear_combination hi)
    have h0 : A 0 = 0 := rel.2 2
    have h1 : A 1 = 0 := by
      by_contra hn
      have ha := (mul_eq_zero.mp (show A 1*a = 0 from rel.2 0)).resolve_left hn
      have hd := (mul_eq_zero.mp (show A 1*d = 0 from rel.2 1)).resolve_left hn
      obtain ⟨i,j,ne⟩ := ne
      exact ne (by simp [e,ha,hd])
    exact ⟨by simpa [h1] using rel.1,fun l => by fin_cases l; exact h0; exact h1⟩
  refine ⟨_,free,strip_hollow free range ho bounds,?_⟩
  intro l
  fin_cases l
  · exact ⟨0,![0,0,1],fun i => by simp [Fin.sum_univ_succ]⟩
  · exact ⟨c,![a,d,0],fun i => by simp [Fin.sum_univ_succ,e]; ring⟩

assert_kernel_only strip_hollow
assert_kernel_only mid_project
end Zakharov.Slice
