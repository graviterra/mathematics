import TetraStereo.Combinatorics.GeoFlagDefs

/-! # Choosing axes transverse to a distinguished direction -/
namespace Zakharov.Specialize.Triple
open scoped Classical
variable {K : Type} [Field K] [Fintype K] {x y z : E K}

theorem spans_three (h : ∀ a b c : K, a • x + b • y + c • z = 0 →
    a = 0 ∧ b = 0 ∧ c = 0) : Frame x y z := by
  let t (u : E K) := u 0 • x + u 1 • y + u 2 • z
  have hi : Function.Injective t := by
    intro u v e
    obtain ⟨h₀,h₁,h₂⟩ := h (u 0-v 0) (u 1-v 1) (u 2-v 2) (by
      simp only [sub_smul]
      unfold t at e
      rw [show u 0 • x - v 0 • x + (u 1 • y - v 1 • y) + (u 2 • z - v 2 • z) =
        (u 0 • x + u 1 • y + u 2 • z) - (v 0 • x + v 1 • y + v 2 • z) by abel,e,sub_self])
    funext i
    fin_cases i
    · exact sub_eq_zero.mp h₀
    · exact sub_eq_zero.mp h₁
    · exact sub_eq_zero.mp h₂
  intro w
  obtain ⟨u,he⟩ := Finite.surjective_of_injective hi w
  exact ⟨u 0,u 1,u 2,he.symm⟩

theorem axes (a c d : E K →ₗ[K] K) (ha : a z ≠ 0)
    (hc : c z = 0) (nc : ∃ t, c t ≠ 0) :
    ∃ x y, Frame x y z ∧ a x = 0 ∧ a y = 0 ∧ c y = 0 ∧ (d x = 0 ∨ d y = 0) := by
  obtain ⟨t,ht⟩ := nc
  let p := t - (a t / a z) • z
  have ap : a p = 0 := by simp [p,div_mul_cancel₀ _ ha]
  have cp : c p ≠ 0 := by simpa [p,hc] using ht
  obtain ⟨v,hv⟩ := outside p z
  let q := v - (a v / a z) • z - (c v / c p) • p
  have aq : a q = 0 := by simp [q,ap,div_mul_cancel₀ _ ha]
  have cq : c q = 0 := by simp [q,hc,div_mul_cancel₀ _ cp]
  have nq : q ≠ 0 := by
    intro h
    apply hv
    refine ⟨c v/c p,a v/a z,?_⟩
    exact sub_eq_iff_eq_add.mp (sub_eq_zero.mp h)
  let r := d p / d q
  let x := p - r • q
  have ax : a x = 0 := by simp [x,ap,aq]
  have cx : c x ≠ 0 := by simpa [x,cq] using cp
  refine ⟨x,q,?_,ax,aq,cq,?_⟩
  · apply spans_three
    intro i j k he
    have h0 : i = 0 := by
      have h := congrArg c he
      simp only [map_add,map_smul,smul_eq_mul,cq,hc,mul_zero,add_zero,map_zero] at h
      exact (mul_eq_zero.mp h).resolve_right cx
    have h2 : k = 0 := by
      have h := congrArg a he
      simp only [map_add,map_smul,smul_eq_mul,ax,aq,mul_zero,zero_add,map_zero] at h
      exact (mul_eq_zero.mp h).resolve_right ha
    rw [h0,h2,zero_smul,zero_smul,zero_add,add_zero] at he
    exact ⟨h0,(smul_eq_zero.mp he).resolve_right nq,h2⟩
  · by_cases h : d q = 0
    · exact Or.inr h
    · exact Or.inl (by simp [x,r,div_mul_cancel₀ _ h])

omit [Fintype K] in
theorem scaled (b : E K →ₗ[K] K) (r : K) (hr : r ≠ 0) (x : E K) :
    ∃ u : K, u ≠ 0 ∧ (b (u • x) = 0 ∨ b (u • x) = r) := by
  by_cases h : b x = 0
  · exact ⟨1,one_ne_zero,Or.inl (by simp [h])⟩
  · exact ⟨r/b x,div_ne_zero hr h,Or.inr (by simp [div_mul_cancel₀ _ h])⟩

def Uniform (a : E K →ₗ[K] K) (x y z : E K) :=
  ∃ t : K, (a x = 0 ∨ a x = t) ∧ (a y = 0 ∨ a y = t) ∧ (a z = 0 ∨ a z = t)

theorem balance (a b c d : E K →ₗ[K] K) (ha : a z ≠ 0)
    (hc : c z = 0) (hd : d z = 0) (nc : ∃ t, c t ≠ 0) :
    ∃ x y, Frame x y z ∧ Uniform a x y z ∧ Uniform b x y z ∧
      Uniform c x y z ∧ Uniform d x y z := by
  obtain ⟨p,q,f,ap,aq,cq,dy⟩ := axes a c d ha hc nc
  let r := if b z = 0 then 1 else b z
  have nr : r ≠ 0 := by unfold r; split <;> simp_all
  obtain ⟨u,hu,bu⟩ := scaled b r nr p
  obtain ⟨v,hv,bv⟩ := scaled b r nr q
  refine ⟨u • p,v • q,?_,⟨a z,Or.inl (by simp [ap]),Or.inl (by simp [aq]),Or.inr rfl⟩,
    ⟨r,bu,bv,?_⟩,⟨_,Or.inr rfl,Or.inl (by simp [cq]),Or.inl hc⟩,?_⟩
  · intro w
    obtain ⟨i,j,k,e⟩ := f w
    exact ⟨i/u,j/v,k,by rw [smul_smul,smul_smul,div_mul_cancel₀ _ hu,div_mul_cancel₀ _ hv,e]⟩
  · by_cases h : b z = 0
    · exact Or.inl h
    · exact Or.inr (by simp [r,h])
  · rcases dy with h|h
    · exact ⟨_,Or.inl (by simp [h]),Or.inr rfl,Or.inl hd⟩
    · exact ⟨_,Or.inr rfl,Or.inl (by simp [h]),Or.inl hd⟩

assert_kernel_only balance
end Zakharov.Specialize.Triple
