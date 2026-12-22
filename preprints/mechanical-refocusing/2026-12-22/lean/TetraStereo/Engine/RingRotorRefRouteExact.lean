import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRouteOpen

/-!
# Exact attainable sets for arbitrary duration schedules

Each common visible affine space is connected. Its classes under
two-leg moves are relatively open, so one class already fills it.
A single additional sign-reversing leg reaches the other space.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter Endpoint Refocus
open scoped InnerProductSpace Topology

namespace VariableTime
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {A T D : X →L[ℝ] X} {U : X → ℝ} {F : X → X} {L : Set ℝ}
  {h t k : ℝ} {x y z d p : X} {n m : ℕ}


variable [FiniteDimensional ℝ X]

theorem from_visible (r : Split F U A T) (ha : AnalyticOnNhd ℝ F univ)
    (hl : h ∈ L) (hn : h ≠ 0) (hy : y-x ∈ (quiet A T L)ᗮ) :
    ∃ n, Legs (leg F L) x (2*n) y := by
  let Z := (quiet A T L)ᗮ
  let f (u : Z) := x + (u : X)
  have opens (u : Z) : ∃ n, ∀ᶠ v in 𝓝 u, Route (leg F L) (f u) n (f v) := by
    obtain ⟨n,_,he⟩ := local_routes r ha hl hn (f u)
    have hc : Continuous f := by unfold f; fun_prop
    refine ⟨n,(hc.continuousAt.eventually he).mono fun v hv => hv ?_⟩
    simpa only [f,add_sub_add_left_eq_sub] using Z.sub_mem v.property u.property
  let D := {u : Z | ∃ n, Route (leg F L) x n (f u)}
  have cl : IsClopen D := by
    constructor
    · apply isOpen_compl_iff.mp
      refine isOpen_iff_mem_nhds.mpr ?_
      intro u hu
      obtain ⟨n,hn⟩ := opens u
      filter_upwards [hn] with v hv
      rintro ⟨m,hm⟩
      exact hu ⟨m+n,hm.trans hv.reverse⟩
    · refine isOpen_iff_mem_nhds.mpr ?_
      rintro u ⟨m,hm⟩
      obtain ⟨n,hn⟩ := opens u
      exact hn.mono fun _ hv => ⟨m+n,hm.trans hv⟩
  have all : D = univ := cl.eq_univ ⟨0,0,by simpa [f] using (Route.stay (R := leg F L) (x := x))⟩
  have he : (⟨y-x,hy⟩ : Z) ∈ D := by rw [all]; exact mem_univ _
  obtain ⟨n,hr⟩ := he
  refine ⟨n,?_⟩
  simpa [f] using hr.legs (leg_symm F L)

theorem flip_apply (A T : X →L[ℝ] X) (L : Set ℝ) (x : X) :
    flip A T L x = x - (2 : ℝ) • (flipSpace A T L).starProjection x := by
  rw [flip,Submodule.reflection_orthogonal_apply,Submodule.reflection_apply,neg_sub,
    two_smul,two_smul]

/-- A union of at most two parallel spaces. The formula describes actual
finite routes with arbitrary refreshed velocities, without taking closures. -/
theorem attainable_eq (r : Split F U A T) (ha : AnalyticOnNhd ℝ F univ)
    (hl : h ∈ L) (hn : h ≠ 0) (x : X) :
    attainable (leg F L) x =
      {y | y-x ∈ (quiet A T L)ᗮ ∨
        y-(x-(2:ℝ) • (flipSpace A T L).starProjection x) ∈ (quiet A T L)ᗮ} := by
  rw [← flip_apply]
  ext y
  constructor
  · rintro ⟨n,e⟩
    exact confined r hl hn e
  have same (hy : y-x ∈ (quiet A T L)ᗮ) : y ∈ attainable (leg F L) x := by
    obtain ⟨n,e⟩ := from_visible r ha hl hn hy
    exact ⟨2*n,e⟩
  rintro (hy|hy)
  · exact same hy
  by_cases rev : ∃ t ∈ L, reverses A T L t
  · obtain ⟨t,ht,ht'⟩ := rev
    let z := (r.complete.atTime |t| (x,0)).1
    have a : Arrival F |t| x z := ⟨_,_,r.complete.run (x,0),by rw [r.complete.start],rfl⟩
    have hz := arrival_flip r hl hn ht ht' a
    have hz' : flip A T L x-z ∈ (quiet A T L)ᗮ := by
      simpa using (quiet A T L)ᗮ.neg_mem hz
    obtain ⟨n,e⟩ := from_visible r ha hl hn (subtract_trans hy hz')
    have first : Legs (leg F L) x 1 z := Legs.stay.step ⟨t,ht,a⟩
    exact ⟨1+2*n,first.trans e⟩
  · push Not at rev
    rw [flip_fixed rev] at hy
    exact same hy

assert_kernel_only from_visible
assert_kernel_only flip_apply
assert_kernel_only attainable_eq

end VariableTime

end TetraStereo.Engine.RingSaddle.Passage
end
