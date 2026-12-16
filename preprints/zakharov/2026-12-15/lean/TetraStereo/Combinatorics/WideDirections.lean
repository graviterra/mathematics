import TetraStereo.Combinatorics.WideCompletions

/-! # Three directions in a pencil over a field -/
namespace Zakharov.Family
variable {K ι : Type} [Field K]

private theorem split2 (y z : ι → K) (a b c d : K) (hn : a*d-b*c ≠ 0) (p q : K) :
    ∃ r s : K, ∀ i, p*y i + q*z i = r*(a*y i+b*z i)+s*(c*y i+d*z i) := by
  refine ⟨(p*d-q*c)/(a*d-b*c),(a*q-b*p)/(a*d-b*c),fun i => ?_⟩
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,eq_div_iff hn]
  ring

private theorem other (a b c d : K) (hn : a*d-b*c ≠ 0)
    (u v : K) (hne : u ≠ 0 ∨ v ≠ 0) : u*b-v*a ≠ 0 ∨ u*d-v*c ≠ 0 := by
  by_contra! h
  rcases hne with hne|hne
  · apply mul_ne_zero hne hn
    linear_combination a*h.2 - c*h.1
  · apply mul_ne_zero hne hn
    linear_combination b*h.2 - d*h.1

theorem normalize_three (y z : ι → K) (a b : Fin 3 → K) (hne : ∀ g, a g ≠ 0 ∨ b g ≠ 0) :
    ∃ (Y Z : ι → K) (c d : K) (v : Fin 3 → ι → K),
      (∀ g, v g = Y ∨ v g = Z) ∧
      (∀ g, (∃ t : K, ∀ i, a g*y i+b g*z i = t*Y i) ∨
        (∃ t : K, ∀ i, a g*y i+b g*z i = t*Z i) ∨
        (∃ t : K, ∀ i, a g*y i+b g*z i = t*(c * Y i + d * Z i))) ∧
      (∀ g (p q:K), ∃ r s:K, ∀ i, p*y i+q*z i = r*(a g*y i+b g*z i)+s*v g i) := by
  let Y := fun i => a 0*y i+b 0*z i
  obtain ⟨u,v,hn,h1⟩ : ∃ u v : K, a 0*v-b 0*u ≠ 0 ∧
      ((∃ t : K, ∀ i, a 1*y i+b 1*z i = t*Y i) ∨
        (∃ t : K, ∀ i, a 1*y i+b 1*z i = t*(u*y i+v*z i))) := by
    by_cases he : a 0*b 1-b 0*a 1 = 0
    · rcases hne 0 with h|h
      · refine ⟨0,1,by simpa using h,Or.inl ⟨a 1 / a 0,fun i => ?_⟩⟩
        unfold Y
        field_simp
        linear_combination z i * he
      · refine ⟨1,0,by simpa using h,Or.inl ⟨b 1 / b 0,fun i => ?_⟩⟩
        unfold Y
        field_simp
        linear_combination -y i * he
    · exact ⟨a 1,b 1,he, Or.inr ⟨1,by simp⟩⟩
  let Z := fun i => u*y i+v*z i
  have hcomp (g : Fin 3) : ∃ V, (V = Y ∨ V = Z) ∧
      ∀ p q : K, ∃ r s : K, ∀ i, p*y i+q*z i = r*(a g*y i+b g*z i)+s*V i := by
    rcases other _ _ _ _ hn _ _ (hne g) with h|h
    · exact ⟨Y,Or.inl rfl,split2 y z _ _ _ _ h⟩
    · exact ⟨Z,Or.inr rfl,split2 y z _ _ _ _ h⟩
  choose V hV hc using hcomp
  obtain ⟨c,d,he⟩ := split2 y z _ _ _ _ hn (a 2) (b 2)
  refine ⟨Y,Z,c,d,V,hV,?_,hc⟩
  intro g
  fin_cases g
  · left; exact ⟨1,by simp [Y]⟩
  · exact h1.imp_right Or.inl
  · right; right
    exact ⟨1,fun i => by rw [one_mul]; exact he i⟩

assert_kernel_only normalize_three
end Zakharov.Family
