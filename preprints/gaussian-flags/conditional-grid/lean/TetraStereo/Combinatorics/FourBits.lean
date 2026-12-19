import TetraStereo.Combinatorics.GridDefect

/-! A fourth independent bit converts the six projections into failures of
containment. The input is the common chart on the first three bits, plus
two mixed lines through a common first axis in each row. -/
namespace Graviterra.FourBits
open Module Graviterra.GridDefect
noncomputable section
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]
local notation "M" => V →ₗ[K] W

/-- The graph through a fixed first axis determines the other axis map.
The projection fixes the first axis and kills the second. -/
lemma align (a b c : M) (π : W →ₗ[K] V)
    (pa : ∀ v, π (a v) = v) (pb : ∀ v, π (b v) = 0)
    (pc : ∀ v, π (c v) = 0)
    (line : LinearMap.range (a + b) = LinearMap.range (a + c)) :
    b = c := by
  ext v
  have h : (a+b) v ∈ LinearMap.range (a+c) := by
    rw [← line]
    exact ⟨v,rfl⟩
  obtain ⟨u,hu⟩ := h
  simp only [LinearMap.add_apply] at hu
  have e := congrArg π hu
  simp only [map_add, pa, pb, pc, add_zero] at e
  subst u
  exact (add_left_cancel hu).symm

structure Join (a b c : M) where
  proj : W →ₗ[K] V
  pa : ∀ v, proj (a v) = v
  pb : ∀ v, proj (b v) = 0
  pc : ∀ v, proj (c v) = 0
  line : LinearMap.range (a + b) = LinearMap.range (a + c)

/-- a is p, b is r+pq on the three-bit chart, u is r+w.
The fresh chart uses b',u'. Its sum is the axis w+pq.
The row projection kills w and reads r. -/
structure Row (entry : Module.End K V) (out : Submodule K W) (π : W →ₗ[K] V) where
  a : M
  b : M
  b' : M
  u : M
  u' : M
  jb : Join a b b'
  ju : Join a u u'
  chart : LinearMap.range (b'+u') = out
  third : ∀ v, π (u v) = v
  quad : ∀ v, π (b v) + v = entry v

lemma project {e : Module.End K V} {S : Submodule K W} {π : W →ₗ[K] V}
    (h : Row e S π) : LinearMap.range e = S.map π := by
  have hb := align _ _ _ h.jb.proj h.jb.pa h.jb.pb h.jb.pc h.jb.line
  have hu := align _ _ _ h.ju.proj h.ju.pa h.ju.pb h.ju.pc h.ju.line
  have he : e = π.comp (h.b'+h.u') := by
    ext v
    simp only [LinearMap.comp_apply, LinearMap.add_apply, ← hb, ← hu, map_add,
      h.third, h.quad]
  rw [he, LinearMap.range_comp, h.chart]

variable [FiniteDimensional K V]
theorem six_leaks (c : Coeff K V) (surj : LinearMap.range (last c) = ⊤)
    (S : Fin 6 → Submodule K W) (π : Fin 6 → W →ₗ[K] V)
    (h : ∀ i, Row (entries c i) (S i) (π i)) :
    finrank K V ≤ ∑ i, finrank K ((S i).map (π i)) := by
  rw [show (∑ i, finrank K ((S i).map (π i))) = ∑ i, finrank K (LinearMap.range (entries c i)) by
    exact Finset.sum_congr rfl (fun i _ => congrArg (fun R : Submodule K V => finrank K R) (project (h i)).symm)]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, Nat.add_zero]
  change finrank K V ≤ r (entries c 0) + (r (entries c 1) + (r (entries c 2) + (r (entries c 3) + (r (entries c 4) + r (entries c 5)))))
  simpa only [Nat.add_assoc] using six_lower c surj

theorem impossible [Nontrivial V] (c : Coeff K V) (surj : LinearMap.range (last c) = ⊤)
    (S : Fin 6 → Submodule K W) (π : Fin 6 → W →ₗ[K] V)
    (h : ∀ i, Row (entries c i) (S i) (π i))
    (contained : ∀ i, S i ≤ LinearMap.ker (π i)) : False := by
  have e : ∀ i, (S i).map (π i) = ⊥ := by
    intro i
    apply eq_bot_iff.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact (LinearMap.mem_ker.mp (contained i hx) : π i x = 0)
  have z : (∑ i, finrank K ((S i).map (π i))) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [e i, finrank_bot]
  have b := six_leaks c surj S π h
  rw [z] at b
  exact (not_le_of_gt (show 0 < finrank K V from finrank_pos)) b

end
end Graviterra.FourBits
#print axioms Graviterra.FourBits.align
#print axioms Graviterra.FourBits.project
#print axioms Graviterra.FourBits.six_leaks
#print axioms Graviterra.FourBits.impossible
