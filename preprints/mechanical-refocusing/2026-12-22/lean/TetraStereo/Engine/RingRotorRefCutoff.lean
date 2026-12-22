import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefNetworkJet

/-!
# No scalar direction first appears strictly later than cubic order
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
open Endpoint
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F G : X → X} {U V : X → ℝ} {L M : Set ℝ} {h B C : ℝ}
  {x y p d : X} {z : X × X} {R : X → X → Prop} {D : Set X} {n : ℕ}
  {A : X →L[ℝ] X} {f : X → X}

open Refocus
variable {T H : X →L[ℝ] X} {b σ K k : ℝ} {q v w u : ℝ → X}

open MeasureTheory
variable {s : ℝ}

variable {P : X →L[ℝ] X} {N : ℝ → X → X}


theorem Cubic.escape (c : Cubic F P A T N) (hc : Complete F)
    (ha : AnalyticOnNhd ℝ F univ) (hu : Work F U) (hd : d ∉ quiet A T L) :
    ∃ t ∈ L, ShowsOrder hc |t| d 1 ∨ ShowsOrder hc |t| d 3 := by
  obtain ⟨w,u,hw,hu',mw⟩ := linear_response P d
  obtain ⟨q,v,hq,hv,mq⟩ := linear_response A d
  by_contra! hn
  apply hd
  refine ⟨q,v,hq,hv,mq,fun t ht => ?_⟩
  have h1 : w |t| = 0 := by
    by_contra he
    exact (hn t ht).1 (hu' ▸ c.linear_reading hc ha hu mw hw he)
  apply c.undetected mw hw mq hq (hv.trans hu'.symm) (abs_nonneg t) h1
  intro y hy
  by_contra he
  have hp : 0 < |t| := by
    apply lt_of_le_of_ne (abs_nonneg t)
    intro eq
    have hz : y = 0 := le_antisymm (hy.2.trans_eq eq.symm) hy.1
    exact he (by rw [hz,hw,map_zero])
  exact (hn t ht).2 (hu' ▸ c.third_reading hc ha hu hp mw hw h1 ⟨y,hy,he⟩)

omit [FiniteDimensional ℝ X] in
theorem ShowsOrder.some_value {hc : Complete F} (s : ShowsOrder hc h d n) :
    ∃ p, ⟪d,(hc.atTime h (0,p)).1⟫_ℝ ≠ 0 := by
  obtain ⟨p,g,hg,hg₀,hp⟩ := s
  have ht := (hg.continuousAt.eventually_ne hg₀).filter_mono (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
  obtain ⟨a,ha,hn⟩ := (ht.and self_mem_nhdsWithin).exists
  exact ⟨a • p,by rw [hp]; exact mul_ne_zero (pow_ne_zero n (show a ≠ 0 from hn)) ha⟩

/-- A projected displacement absent through order three is absent
at all launch speeds at every surveyed lag. The converse holds too. -/
theorem cubic_test (c : Cubic F P A T N) (r : Split F U A T)
    (ha : AnalyticOnNhd ℝ F univ) (hl : h ∈ closure L) (hn : h ≠ 0) :
    d ∉ missed F L ↔ ∃ t ∈ closure L,
      ShowsOrder r.complete |t| d 1 ∨ ShowsOrder r.complete |t| d 3 := by
  rw [r.missed_eq]
  refine ⟨fun hd => c.escape r.complete ha r.work hd,?_⟩
  rintro ⟨t,ht,h₁⟩ hd
  have hz (p : X) : ⟪d,(r.complete.atTime t (0,p)).1⟫_ℝ = 0 := by
    have e := cloud.contains (x := (0:X)) r.complete ht (p := p) (lt_add_one _)
    have v := quiet_at_rest r hl hn c.still (cloud.edge e) d hd
    rwa [sub_zero] at v
  have hh := blind_absolute r.complete r.regular hz
  rcases h₁ with h₁|h₁
  · obtain ⟨p,hp⟩ := h₁.some_value
    exact hp (hh p)
  · obtain ⟨p,hp⟩ := h₁.some_value
    exact hp (hh p)

assert_kernel_only Cubic.escape
assert_kernel_only ShowsOrder.some_value
assert_kernel_only cubic_test

end TetraStereo.Engine.RingSaddle.Passage
end
