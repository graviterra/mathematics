import TetraStereo.Combinatorics.GeoFlagAxes

/-! # Four patches containing a distinguished two-child split -/
namespace Zakharov.Specialize.Triple
open scoped Classical
variable {K : Type} [Field K] [Fintype K] {x y z : E K}

def Short (Y : Fin 3 → E K) (h : E K) :=
  ∃ i j : Fin 3, h = Y i ∨ h = Y i - Y j

omit [Fintype K] in
theorem Short.axis (Y : Fin 3 → E K) (i : Fin 3) : Short Y (Y i) := ⟨i,i,Or.inl rfl⟩

omit [Fintype K] in
private theorem eliminate {Y : Fin 3 → E K} (a : E K →ₗ[K] K)
    (i k : Fin 3) (h : a (Y i) = 0 ∨ a (Y i) = a (Y k)) :
    ∃ u : K, Short Y (Y i - u • Y k) ∧ a (Y i - u • Y k) = 0 := by
  rcases h with h|h
  · exact ⟨0,by simpa using Short.axis Y i,by simp [h]⟩
  · exact ⟨1,⟨i,k,Or.inr (by simp)⟩,by simp [h]⟩

omit [Fintype K] in
private theorem cut {Y : Fin 3 → E K} (a : E K →ₗ[K] K) (i j k : Fin 3)
    (hf : Frame (Y i) (Y j) (Y k))
    (hi : a (Y i) = 0 ∨ a (Y i) = a (Y k)) (hj : a (Y j) = 0 ∨ a (Y j) = a (Y k)) :
    ∃ p q r, Short Y p ∧ Short Y q ∧ Short Y r ∧ Frame p q r ∧ a p = 0 ∧ a q = 0 := by
  obtain ⟨u,hu,hp⟩ := eliminate a i k hi
  obtain ⟨v,hv,hq⟩ := eliminate a j k hj
  refine ⟨_,_,_,hu,hv,Short.axis Y k,?_,hp,hq⟩
  intro w
  obtain ⟨s,t,e,he⟩ := hf w
  refine ⟨s,t,e+s*u+t*v,?_⟩
  simp only [he,smul_sub,add_smul,smul_smul]
  abel

omit [Fintype K] in
theorem Uniform.cut (a : E K →ₗ[K] K) (hf : Frame x y z) (h : Uniform a x y z)
    :
    ∃ p q r, Short ![x,y,z] p ∧ Short ![x,y,z] q ∧ Short ![x,y,z] r ∧
      Frame p q r ∧ a p = 0 ∧ a q = 0 := by
  obtain ⟨t,hx,hy,hz⟩ := h
  rcases hz with hz|hz
  · rcases hy with hy|hy
    · exact Triple.cut a 1 2 0 (fun w => by
        obtain ⟨u,v,s,e⟩ := hf w
        exact ⟨v,s,u,by change w = v • y + s • z + u • x; rw [e]; abel⟩)
        (Or.inl hy) (Or.inl hz)
    · apply Triple.cut a 0 2 1
      · intro w
        obtain ⟨u,v,s,e⟩ := hf w
        exact ⟨u,s,v,by change w = u • x + s • z + v • y; rw [e]; abel⟩
      · exact hx.imp_right (fun e => e.trans hy.symm)
      · exact Or.inl hz
  · exact Triple.cut a 0 1 2 hf (hx.imp_right (fun e => e.trans hz.symm))
      (hy.imp_right (fun e => e.trans hz.symm))

theorem flag_position (X Z : Fin 4 → E K) (ind : ∀ g, Indep (X g) (Z g))
    (child : ∀ g : Fin 4, 2 ≤ g → X g = z)
    (sep : ¬∀ g : Fin 4, g < 2 → Pair (X g) (Z g) z) :
    ∃ (Y : Fin 3 → E K) (P Q R : Fin 4 → E K), Y 2 = z ∧ ∀ g,
      Short Y (P g) ∧ Short Y (Q g) ∧ Short Y (R g) ∧ Frame (P g) (Q g) (R g) ∧
        ∀ t, Pair (X g) (Z g) t ↔ Pair (P g) (Q g) t := by
  choose n hn he using fun g => normal (ind g)
  have ch (g : Fin 4) (hg : 2 ≤ g) : n g z = 0 :=
    (he g z).mpr ⟨1,0,by simp [child g hg]⟩
  have other : n 0 z ≠ 0 ∨ n 1 z ≠ 0 := by
    by_contra! h
    apply sep
    intro g hg
    apply (he g z).mp
    rcases (show g = 0 ∨ g = 1 by omega) with rfl|rfl
    · exact h.1
    · exact h.2
  obtain ⟨x,y,f,h0,h1,h2,h3⟩ :
      ∃ x y, Frame x y z ∧ Uniform (n 0) x y z ∧ Uniform (n 1) x y z ∧
        Uniform (n 2) x y z ∧ Uniform (n 3) x y z := by
    rcases other with h|h
    · exact balance _ _ _ _ h (ch 2 (by decide)) (ch 3 (by decide)) (hn 2)
    · obtain ⟨x,y,hf,h1,h0,h2,h3⟩ := balance (n 1) (n 0) (n 2) (n 3)
        h (ch 2 (by decide)) (ch 3 (by decide)) (hn 2)
      exact ⟨x,y,hf,h0,h1,h2,h3⟩
  have u : ∀ g, Uniform (n g) x y z := by
    intro g
    fin_cases g
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  choose P Q R hp hq hr hf ap aq using fun g => Uniform.cut (n g) f (u g)
  exact ⟨![x,y,z],P,Q,R,rfl,fun g => ⟨hp g,hq g,hr g,hf g,fun t =>
    (he g t).symm.trans (reduce (hf g) (n g) (hn g) (ap g) (aq g) t)⟩⟩

assert_kernel_only flag_position
end Zakharov.Specialize.Triple
