import TetraStereo.Combinatorics.ShortExactTrio

/-!
# One scalar and one minor per support

A pair of prime-valued directions handles all sums except those
annihilated by both. For the latter, a single local detector of any
one of the sums places all the remaining sums on a prime-field ray.
-/
namespace Zakharov.Transport.Trio
open Specialize.Triple Plane
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

def Reads (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] (V : E K → Prop) (x : E K) :=
  ∀ v, V v → ∃ a : ZMod p, test x v = algebraMap (ZMod p) K a

def Seen (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] (V : E K → Prop) :=
  ∀ v, V v → ∃ x, Reads p V x ∧ test x v ≠ 0

variable {V : E K → Prop} {x y a b c : E K}

theorem ray (h : Seen p V) (f : Frame a b c) :
    ∃ t : K, t ≠ 0 ∧ ∀ φ : K →ₗ[ZMod p] ZMod p, φ t ≠ 0 →
      ∀ v, V v → test a v = 0 → test b v = 0 → φ (test c v) ≠ 0 := by
  have nz (v : E K) (hv : V v) (ha : test a v = 0) (hb : test b v = 0) :
      test c v ≠ 0 := by
    obtain ⟨w,_,hw⟩ := h v hv
    obtain ⟨r,s,t,rfl⟩ := f w
    exact fun e => hw (by simp [combine3,ha,hb,e])
  by_cases good : ∃ v, V v ∧ test a v = 0 ∧ test b v = 0
  · obtain ⟨v,hv,ha,hb⟩ := good
    obtain ⟨w,hw,nw⟩ := h v hv
    obtain ⟨r,s,t,rfl⟩ := f w
    have nt : t ≠ 0 := by
      intro e
      apply nw
      rw [combine3,ha,hb,e]
      ring
    refine ⟨t⁻¹,inv_ne_zero nt,fun φ ht u hu h₁ h₂ => ?_⟩
    obtain ⟨d,hd⟩ := hw u hu
    rw [combine3,h₁,h₂,mul_zero,mul_zero,add_zero,zero_add] at hd
    have eq : test c u = d • t⁻¹ := by
      rw [Algebra.smul_def,←hd,mul_comm t,mul_inv_cancel_right₀ nt]
    have nd : d ≠ 0 := fun bad => nz u hu h₁ h₂ (by rw [eq,bad,zero_smul])
    rw [eq,map_smul,smul_eq_mul]
    exact mul_ne_zero nd ht
  · exact ⟨1,one_ne_zero,fun _ _ v hv ha hb => (good ⟨v,hv,ha,hb⟩).elim⟩

private theorem frame_ind [Finite K] (f : Frame a b c) : Indep a b := by
  letI := Fintype.ofFinite K
  constructor
  · obtain ⟨z,nz⟩ := outside b c
    obtain ⟨r,s,t,e⟩ := f z
    exact fun h => nz ⟨s,t,by simpa [h] using e⟩
  · intro k hk
    obtain ⟨z,nz⟩ := outside a c
    obtain ⟨r,s,t,e⟩ := f z
    exact nz ⟨r+s*k,t,by rw [e,hk,smul_smul,add_smul]⟩

private theorem det [Finite K] {r s t u : K}
    (f : Frame (r • x + s • y) (t • x + u • y) c) :
    wedge ![r,t] ![s,u] ≠ 0 := by
  have hi := frame_ind f
  intro e
  change r*u - t*s = 0 at e
  by_cases hs : s = 0
  · have hr : r ≠ 0 := fun h => hi.1 (by simp [h,hs])
    have hu : u = 0 := (mul_eq_zero.mp (by simpa [hs] using e : r*u = 0)).resolve_left hr
    apply hi.2 (t/r)
    rw [hs,hu,zero_smul,add_zero,add_zero,smul_smul,div_mul_cancel₀ _ hr]
  · have h : u/s*r = t := by
      rw [div_mul_eq_mul_div,div_eq_iff hs,mul_comm]
      exact sub_eq_zero.mp e
    apply hi.2 (u/s)
    rw [smul_add,smul_smul,smul_smul,div_mul_cancel₀ _ hs,h]

theorem guard [Finite K] {U : Fin 3 → E K} (h : Seen p V)
    (hx : Reads p V x) (hy : Reads p V y) (had : Adapted p U x y) :
    ∃ t : K, ∃ z w : Fin 2 → K, t ≠ 0 ∧ wedge z w ≠ 0 ∧
      ∀ φ : K →ₗ[ZMod p] ZMod p, φ t ≠ 0 → wedge (φ ∘ z) (φ ∘ w) ≠ 0 →
        ∀ v, V v → ¬ ∀ j, φ (test (U j) v) = 0 := by
  obtain ⟨a,b,c,f,⟨r,s,rfl⟩,⟨t,u,rfl⟩,A,B,C⟩ := had
  obtain ⟨d,nd,g⟩ := ray h f
  refine ⟨d,_,_,nd,det f,fun φ nz good v hv bad => ?_⟩
  obtain ⟨i,hi⟩ := hx v hv
  obtain ⟨j,hj⟩ := hy v hv
  have left := A φ v bad
  have right := B φ v bad
  have eq (l k : K) : test (l • x + k • y) v = i • l + j • k := by
    rw [combine,hi,hj,Algebra.smul_def,Algebra.smul_def,mul_comm l,mul_comm k]
  rw [eq,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at left right
  change φ r * φ u - φ t * φ s ≠ 0 at good
  have ei : i = 0 := by
    apply (mul_eq_zero.mp (show i * (φ r * φ u - φ t * φ s) = 0 from ?_)).resolve_right good
    linear_combination φ u * left - φ s * right
  have ej : j = 0 := by
    apply (mul_eq_zero.mp (show j * (φ r * φ u - φ t * φ s) = 0 from ?_)).resolve_right good
    linear_combination φ r * right - φ t * left
  exact g φ nz v hv (by simp [eq,ei,ej]) (by simp [eq,ei,ej]) (C φ v bad)

assert_kernel_only ray
assert_kernel_only guard
#print axioms Zakharov.Transport.Trio.guard
end Zakharov.Transport.Trio
