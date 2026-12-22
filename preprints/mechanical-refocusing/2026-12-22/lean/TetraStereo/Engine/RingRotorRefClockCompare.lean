import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefClockLocal

/-!
# Unknown sampling sets

Once the resting maps separate the nonnegative times on the visible
space, a compact reference set of durations with empty interior is
identified against arbitrary schedules and arbitrary gradient rivals.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped InnerProductSpace Topology
open Endpoint Refocus

namespace Clock

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {A T P J : X →L[ℝ] X} {U V : X → ℝ} {F G : X → X} {N : ℝ → X → X}
  {L M K : Set ℝ} {h t s k : ℝ} {x y z d : X}

def durations (L : Set ℝ) := closure (abs '' L)

theorem duration_nonneg (hs : s ∈ durations L) : 0 ≤ s :=
  closure_minimal (by rintro _ ⟨a,_,rfl⟩; exact abs_nonneg a) isClosed_Ici hs

theorem observation_le (F : X → X) (hl : L ⊆ closure M) :
    observation F L ⊆ observation F M := by
  refine closure_minimal ?_ isClosed_closure
  rintro ⟨x,y,b⟩ ⟨_,⟨q,v,t,m,ht,rfl,rfl,rfl⟩,hk⟩
  have cq : Continuous q := continuous_iff_continuousAt.mpr fun s => (m.position s).continuousAt
  have cp : Continuous (fun s => (q 0,q s,b)) := by fun_prop
  apply closure_minimal _ (isClosed_closure.preimage cp) (hl ht)
  exact fun s hs => subset_closure (s := possible (travel F M))
    ⟨_,⟨_,_,s,m,hs,rfl,rfl,rfl⟩,hk⟩

theorem observation_durations (F : X → X) (L : Set ℝ) :
    observation F (durations L) = observation F L := by
  have eq : observation F (durations L) = observation F (abs '' L) :=
    Set.Subset.antisymm (observation_le F Subset.rfl) (observation_le F
      (fun _ h => subset_closure (subset_closure h)))
  rw [eq]
  unfold observation
  rw [travel_abs_image]

variable [FiniteDimensional ℝ X]

theorem selected_time (hc : Complete F) (hw : Work F U) (hf : AnalyticOnNhd ℝ F univ)
    (sep : separates hc J) (hs : 0 ≤ s) (hk : IsCompact K) (hg : interior K = ∅)
    (hp : ∀ u ∈ K, 0 ≤ u)
    (cover : ∀ x, ∃ t ∈ K, (hc.atTime t (J x,0)).1 = (hc.atTime s (J x,0)).1) :
    s ∈ K := by
  obtain ⟨t,ht,eq⟩ := select_rest hc hw hf sep hs hk hg cover
  rwa [← sep _ _ (hp t ht) hs eq]

theorem recover (r : Split F U A T) (hf : AnalyticOnNhd ℝ F univ)
    (hl : h ∈ L) (hn : h ≠ 0)
    (hk : IsCompact (durations L)) (hg : interior (durations L) = ∅)
    (sep : separates r.complete (outside (quiet A T (durations L))))
    (hv : Work G V) (he : observation F L = observation G M) :
    durations L = durations M := by
  let J := outside (quiet A T (durations L))
  have hh : |h| ∈ durations L := subset_closure (mem_image_of_mem _ hl)
  have ha := abs_ne_zero.mpr hn
  have obs : observation F (durations L) = observation G (durations M) := by
    rw [observation_durations,observation_durations,he]
  have eq := projected_eq obs J
  have projF : ∀ q v, Motion F q v → Motion F (J ∘ q) (J ∘ v) :=
    fun _ _ m => r.outside_motion hh ha (fun _ => by simp) m
  have projG : ∀ q v, Motion G q v → Motion F (J ∘ q) (J ∘ v) := by
    have sub (x) : F x - G x ∈ quiet A T (durations L) := by
      have a := r.hidden hv obs x
      rwa [show closure (durations L) = durations L from closure_closure] at a
    exact fun _ _ m => r.outside_motion hh ha sub m
  have compactL : IsCompact (closure (durations L)) := by
    simpa only [durations,closure_closure] using hk
  have sub : durations M ⊆ durations L := by
    intro s hs
    apply selected_time r.complete r.work hf sep (duration_nonneg hs) hk hg
      (fun _ => duration_nonneg)
    intro x
    have rep := rest_report r.complete hh x
    rw [obs] at rep
    have hit := recorded r.complete r.regular projG rep hs
    rw [← eq] at hit
    simpa only [durations,closure_closure] using extracted r.complete r.regular projF compactL hit
  have compactM : IsCompact (durations M) := hk.of_isClosed_subset isClosed_closure sub
  have gapM : interior (durations M) = ∅ :=
    Set.eq_empty_of_subset_empty ((interior_mono sub).trans hg.le)
  refine Set.Subset.antisymm (fun s hs => ?_) sub
  apply selected_time r.complete r.work hf sep (duration_nonneg hs) compactM gapM
    (fun _ => duration_nonneg)
  intro x
  have hit := recorded r.complete r.regular projF (rest_report r.complete hs x) hs
  rw [eq] at hit
  have compactM' : IsCompact (closure (durations M)) := by
    simpa only [durations,closure_closure] using compactM
  simpa only [durations,closure_closure] using extracted r.complete r.regular projG compactM' hit

theorem phase (r : Split F U A T) (hc : Complete G) (hd : ContDiff ℝ 1 G) (hv : Work G V)
    (he : observation F L = observation G M) (eq : durations L = durations M) :
    ∀ t ∈ closure (AddSubgroup.closure L : Set ℝ), r.complete.atTime t = hc.atTime t := by
  apply (r.generated_iff hc hd hv).mp
  rw [he,← observation_durations G M,← eq,observation_durations]

assert_kernel_only durations
assert_kernel_only duration_nonneg
assert_kernel_only observation_le
assert_kernel_only observation_durations
assert_kernel_only selected_time
assert_kernel_only recover
assert_kernel_only phase

end Clock

end TetraStereo.Engine.RingSaddle.Passage
end
