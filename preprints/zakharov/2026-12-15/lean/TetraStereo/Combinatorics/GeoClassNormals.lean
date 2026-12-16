import TetraStereo.Combinatorics.WideDirections

/-! # Finite-field coordinate frames for plane pencils -/
namespace Zakharov.Specialize.Triple
open scoped Classical
variable {K : Type} [Field K] [Fintype K]
abbrev E (K : Type) := Fin 3 → K

def Pair (x y r : E K) := ∃ a b : K, r = a • x + b • y
def Indep (x y : E K) := x ≠ 0 ∧ ∀ a : K, y ≠ a • x

def Frame (x y z : E K) := ∀ r : E K, ∃ a b c : K, r = a • x + b • y + c • z

private def comb (x y z : E K) : E K →ₗ[K] E K where
  toFun t := t 0 • x + t 1 • y + t 2 • z
  map_add' u v := by simp only [Pi.add_apply,add_smul]; abel
  map_smul' u v := by simp only [Pi.smul_apply,smul_eq_mul,smul_add,smul_smul,RingHom.id_apply]

omit [Fintype K] in
theorem Indep.solve {x y : E K} (h : Indep x y) {a b : K}
    (e : a • x + b • y = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hn
    apply h.2 (-(b⁻¹*a))
    rw [neg_smul,← smul_smul,←smul_neg,← eq_neg_of_add_eq_zero_right e,inv_smul_smul₀ hn]
  rw [hb,zero_smul,add_zero] at e
  exact ⟨(smul_eq_zero.mp e).resolve_right h.1,hb⟩

theorem outside (x y : E K) : ∃ z : E K, ¬Pair x y z := by
  by_contra! hn
  have hs : Function.Surjective (fun t : Fin 2 → K => t 0 • x + t 1 • y) := by
    intro r
    obtain ⟨a,b,h⟩ := hn r
    exact ⟨![a,b],h.symm⟩
  have h := Fintype.card_le_of_surjective _ hs
  simp only [E,Fintype.card_fun,Fintype.card_fin] at h
  exact (pow_lt_pow_right₀ (Fintype.one_lt_card (α := K)) (show 2 < 3 by decide)).not_ge h

private theorem coordinate {x y z : E K} (h : Indep x y) (hz : ¬Pair x y z) :
    Function.Bijective (comb x y z) := by
  have hi : Function.Injective (comb x y z) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro t ht
    change t 0 • x + t 1 • y + t 2 • z = 0 at ht
    have h2 : t 2 = 0 := by
      by_contra hn
      apply hz
      refine ⟨-((t 2)⁻¹*t 0),-((t 2)⁻¹*t 1),?_⟩
      rw [neg_smul,neg_smul,←smul_smul,←smul_smul,←neg_add,←smul_add,
        ←smul_neg,← eq_neg_of_add_eq_zero_right ht,inv_smul_smul₀ hn]
    rw [h2,zero_smul,add_zero] at ht
    obtain ⟨h0,h1⟩ := h.solve ht
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  exact ⟨hi,Finite.surjective_of_injective hi⟩

theorem normal {x y : E K} (h : Indep x y) :
    ∃ n : E K →ₗ[K] K, (∃ z, n z ≠ 0) ∧ ∀ r, n r = 0 ↔ Pair x y r := by
  obtain ⟨z,hz⟩ := outside x y
  let e := LinearEquiv.ofBijective _ (coordinate h hz)
  let n : E K →ₗ[K] K := (LinearMap.proj 2).comp e.symm.toLinearMap
  have ker (r : E K) : n r = 0 ↔ Pair x y r := by
    constructor
    · intro hr
      refine ⟨e.symm r 0,e.symm r 1,?_⟩
      have he := e.apply_symm_apply r
      change (e.symm r 0) • x + (e.symm r 1) • y + (e.symm r 2) • z = r at he
      change e.symm r 2 = 0 at hr
      rw [hr,zero_smul,add_zero] at he
      exact he.symm
    · rintro ⟨a,b,rfl⟩
      have he : e ![a,b,0] = a • x + b • y := by
        change a • x + b • y + (0:K) • z = _
        simp
      rw [← he]
      change e.symm (e ![a,b,0]) 2 = 0
      rw [e.symm_apply_apply]
      rfl
  exact ⟨n,⟨z,mt (ker z).mp hz⟩,ker⟩

theorem complete {x : E K} (hx : x ≠ 0) : ∃ y z, Frame x y z := by
  obtain ⟨y,hy⟩ := outside x x
  have ind : Indep x y := ⟨hx,fun a h => hy ⟨a,0,by simpa using h⟩⟩
  obtain ⟨z,hz⟩ := outside x y
  refine ⟨y,z,fun r => ?_⟩
  obtain ⟨t,ht⟩ := (coordinate ind hz).2 r
  exact ⟨t 0,t 1,t 2,ht.symm⟩

omit [Fintype K] in
theorem reduce {x y z : E K} (f : Frame x y z) (n : E K →ₗ[K] K)
    (hn : ∃ w, n w ≠ 0) (h₁ : n x = 0) (h₂ : n y = 0) (r : E K) :
    n r = 0 ↔ Pair x y r := by
  constructor
  · intro hr
    obtain ⟨w,hw⟩ := hn
    obtain ⟨a,b,c,h⟩ := f w
    rw [h,map_add,map_add,map_smul,map_smul,map_smul,h₁,h₂,smul_zero,smul_zero,zero_add,zero_add] at hw
    obtain ⟨u,v,t,e⟩ := f r
    rw [e,map_add,map_add,map_smul,map_smul,map_smul,h₁,h₂,smul_zero,smul_zero,zero_add,zero_add] at hr
    have ht : t = 0 := (smul_eq_zero.mp hr).resolve_right (fun hz => hw (by simp [hz]))
    exact ⟨u,v,by simpa [ht] using e⟩
  · rintro ⟨u,v,rfl⟩
    simp [h₁,h₂]

assert_kernel_only normal
assert_kernel_only complete
assert_kernel_only reduce
end Zakharov.Specialize.Triple
