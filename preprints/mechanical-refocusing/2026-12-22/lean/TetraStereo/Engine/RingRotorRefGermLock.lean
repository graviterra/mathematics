import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefGermParity

/-!
# A stationary germ assigns the right sign to each sampled time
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

theorem SameGerm.lock (r : Axis F d k) (hc : Complete F)
    (hs : ∀ t ∈ L, Real.sin (k*t) = 0) (hg : Complete G)
    (af : AnalyticOnNhd ℝ F univ) (ag : AnalyticOnNhd ℝ G univ)
    (hx : F x = 0)
    (hy : ∀ t ∈ L, (hg.atTime t (x,0)).1 = x) (he : SameGerm F G L L x) :
    ∀ t ∈ L, Reads G d t (Real.cos (k*t)) := by
  have alt (t : ℝ) (ht : t ∈ L) : Real.cos (k*t) = 1 ∨ Real.cos (k*t) = -1 :=
    Real.sin_eq_zero_iff_cos_eq.mp (hs t ht)
  have p (t : ℝ) (ht : t ∈ L) : Reads F d t 1 ∨ Reads F d t (-1) := by
    have e := r.reads (hs t ht)
    rcases alt t ht with hp|hn
    · exact Or.inl (hp ▸ e)
    · exact Or.inr (hn ▸ e)
  have g (t : ℝ) (ht : t ∈ L) := he.sign p hg ag hy ht
  by_cases flip : ∃ u ∈ L, Real.cos (k*u) = -1
  · obtain ⟨u,hu,hf⟩ := flip
    rcases g u hu with plus|minus
    · have same (t : ℝ) (ht : t ∈ L) : Reads G d t 1 := by
        obtain ⟨n,hn⟩ := Real.sin_eq_zero_iff.mp (hs t ht)
        simpa only [one_zpow] using plus.cross hg r.unit (Or.inl rfl) (g t ht) r.positive
          (hs u hu) hf hn
      have bad := (r.reads (hs u hu)).unique hc r.unit (SameGerm.uniform (he.mono fun _ w => w.symm) hc af
        (fun t _ => by rw [still hc af.contDiff hx]) same hu)
      exact (show False by linarith).elim
    · intro t ht
      obtain ⟨n,hn⟩ := Real.sin_eq_zero_iff.mp (hs t ht)
      have hit := minus.cross hg r.unit (Or.inr rfl) (g t ht) r.positive (hs u hu) hf hn
      rwa [← hn,Real.cos_int_mul_pi]
  · have same (t : ℝ) (ht : t ∈ L) : Real.cos (k*t) = 1 :=
      (alt t ht).resolve_right fun h => flip ⟨t,ht,h⟩
    intro t ht
    rw [same t ht]
    exact he.uniform hg ag hy (fun u hu => (same u hu) ▸ r.reads (hs u hu)) ht


assert_kernel_only SameGerm.lock

end TetraStereo.Engine.RingSaddle.Passage
end
