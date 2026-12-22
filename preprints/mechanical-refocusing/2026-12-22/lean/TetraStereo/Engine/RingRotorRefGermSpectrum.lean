import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefGermLock

/-!
# All force discrepancies permitted by an analytic germ lie in the simultaneous resonant space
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

variable {a j t : ℝ}


omit [FiniteDimensional ℝ X] in
theorem travel_abs_insert (F : X → X) (ht : t ∈ L) :
    travel F (insert |t| L) = travel F L := by
  funext x y
  ext k
  constructor
  · rintro ⟨q,v,h,m,hh,hx,hy,hk⟩
    rcases mem_insert_iff.mp hh with rfl|hl
    · rcases le_total 0 t with hp|hn
      · rw [abs_of_nonneg hp] at hy
        exact ⟨_,_,t,m,ht,hx,hy,hk⟩
      · rw [abs_of_nonpos hn] at hy
        refine ⟨_,_,t,m.reverse 0,ht,by simpa,by simpa,?_⟩
        simpa [kinetic] using hk
    · exact ⟨_,_,h,m,hl,hx,hy,hk⟩
  · rintro ⟨q,v,h,m,hh,hx,hy,hk⟩
    exact ⟨_,_,h,m,mem_insert_of_mem _ hh,hx,hy,hk⟩

theorem Refocus.Split.germ_spectrum (r : Split F U A T)
    (af : AnalyticOnNhd ℝ F univ) (hv : Work G V)
    (ag : AnalyticOnNhd ℝ G univ) (hx : F x = 0) (he : SameGerm F G L M x) :
    ∀ y, F y - G y ∈ quiet A T L := by
  intro y
  obtain ⟨q,v,hq,hv0,m⟩ := linear_response A (F y-G y)
  refine ⟨q,v,hq,hv0,m,fun t ht => ?_⟩
  rcases eq_or_ne t 0 with rfl|hne
  · simp [hq]
  have he' : SameGerm F G (insert |t| L) M x := by
    unfold SameGerm observation
    rw [travel_abs_insert F ht]
    exact he
  have hd := r.global_hidden af hv ag hx (subset_closure (mem_insert |t| L))
    (abs_pos.mpr hne) he' y
  obtain ⟨p,u,hp,hu,n,hh⟩ := hd
  have eq : p = q := funext fun s =>
    (n.unique A.contDiff m (hp.trans hq.symm) (hu.trans hv0.symm) s).1
  subst p
  simpa only [abs_abs] using hh |t| (mem_singleton _)

assert_kernel_only travel_abs_insert
assert_kernel_only Refocus.Split.germ_spectrum

end TetraStereo.Engine.RingSaddle.Passage
end
