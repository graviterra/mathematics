import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefReachableGerm
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Deterministic support of exact, fully refreshed position updates

The inputs of the iterated map are an initial position and a finite tuple
of independently chosen velocities. No probability law or numerical
integrator is part of this result.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter Refocus
open scoped Topology

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {F : X → X} {U : X → ℝ} {h : ℝ} {x y : X} {n : ℕ} {A T : X →L[ℝ] X}

/-- Iterate the position update using exactly the velocities supplied,
in order. The previous velocity is discarded at each step. -/
def refresh (hc : Complete F) (h : ℝ) (x : X) : (n : ℕ) → (Fin n → X) → X
  | 0, _ => x
  | n+1, p => (hc.atTime h (refresh hc h x n (Fin.init p),p (Fin.last n))).1

theorem refresh_legs (hc : Complete F) (h : ℝ) (x : X) (n : ℕ) (p : Fin n → X) :
    Legs (Arrival F h) x n (refresh hc h x n p) := by
  induction n with
  | zero => exact Legs.stay
  | succ n ih =>
    let z := (refresh hc h x n (Fin.init p),p (Fin.last n))
    exact (ih (Fin.init p)).step ⟨_,_,hc.run z,by rw [hc.start],rfl⟩

theorem Legs.refresh_eq (e : Legs (Arrival F h) x n y) (hc : Complete F) (hd : ContDiff ℝ 1 F) :
    ∃ p : Fin n → X, refresh hc h x n p = y := by
  induction e with
  | stay => exact ⟨fun _ => 0,rfl⟩
  | @step n b c _ hb ih =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨u,hu⟩ := (Arrival.iff_launch hc hd).mp hb
    exact ⟨Fin.snoc p u,by rw [refresh,Fin.init_snoc,Fin.snoc_last,hp,hu]⟩

variable [FiniteDimensional ℝ X]

theorem refresh_continuous (hc : Complete F) (hd : ContDiff ℝ 1 F) (h : ℝ) (n : ℕ) :
    Continuous (fun z : X × (Fin n → X) => refresh hc h z.1 n z.2) := by
  induction n with
  | zero => exact continuous_fst
  | succ n ih =>
    have ci : Continuous (fun z : X × (Fin (n+1) → X) => (z.1,Fin.init z.2)) :=
      continuous_fst.prodMk (continuous_pi fun i => (continuous_apply i.castSucc).comp continuous_snd)
    exact ((hc.at_continuous hd h).comp ((ih.comp ci).prodMk
      ((continuous_apply (Fin.last n)).comp continuous_snd))).fst

/-- At every starting position the exact refresh process reaches each
nonempty open target from an open set of initial positions and velocity
tuples if and only if there is no quiet mode. -/
theorem Refocus.Split.open_targets_iff (r : Split F U A T) (ha : AnalyticOnNhd ℝ F univ)
    (hh : 0 < h) (x : X) :
    quiet A T {h} = ⊥ ↔ ∀ O : Set X, IsOpen O → O.Nonempty →
      ∃ (n : ℕ) (p : Fin (2*n) → X),
        ∀ᶠ z in 𝓝 (x,p), refresh r.complete h z.1 (2*n) z.2 ∈ O := by
  constructor
  · rintro hq O ho ⟨y,hy⟩
    obtain ⟨n,e⟩ := r.global_legs ha hh hq x y
    obtain ⟨p,hp⟩ := e.refresh_eq r.complete r.regular
    exact ⟨n,p,(refresh_continuous r.complete r.regular h (2*n)).continuousAt.eventually
      (ho.mem_nhds (show refresh r.complete h x (2*n) p ∈ O by rwa [hp]))⟩
  · intro targets
    have hd : Dense (attainable (Arrival F h) x) := by
      apply dense_iff_inter_open.mpr
      intro O ho hn
      obtain ⟨n,p,hp⟩ := targets O ho hn
      exact ⟨_,hp.self_of_nhds,_,refresh_legs r.complete h x (2*n) p⟩
    by_contra hq
    have ht : interior (closure (attainable (Arrival F h) x)) = ∅ :=
      r.thin_orbit (mem_singleton h) hh.ne' hq
        (fun _ _ e => e.edge (mem_singleton h)) x
    rw [dense_iff_closure_eq.mp hd,interior_univ] at ht
    exact Set.univ_nonempty.ne_empty ht

assert_kernel_only refresh_legs
assert_kernel_only Legs.refresh_eq
assert_kernel_only refresh_continuous
assert_kernel_only Refocus.Split.open_targets_iff

end TetraStereo.Engine.RingSaddle.Passage
end
