import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefCyclesBond

/-! # Two distinct closed schedules with identical observations -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Cycles

open Set Real Filter Endpoint Refocus
open scoped Topology InnerProductSpace

variable {f : ℝ → ℝ} {q v : ℝ → ℝ} {a b c t k : ℝ}
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {d : X} {Q V : ℝ → X}

theorem redundant (hd : ⟪d,d⟫_ℝ = 1) (ha : 0 < a) {L : Set ℝ}
    (later : ∀ z : ℝ → ℝ, Continuous z → ∀ T ∈ Icc (√2*π) (2*π), Function.Periodic z T →
      ∃ t : ℕ → ℝ, (∀ i, t i ∈ L ∧ a ≤ t i) ∧ Tendsto (fun i => z (t i)) atTop (𝓝 (z a))) :
    observation (pair d).force (insert a L) = observation (pair d).force L := by
  rw [pair_force]
  apply Subset.antisymm
  · refine closure_minimal ?_ isClosed_closure
    rintro ⟨x,y,b⟩ ⟨k,⟨Q,V,t,m,ht,ex,ey,ek⟩,hb⟩
    change Q 0 = x at ex
    change Q t = y at ey
    change k < b at hb
    subst x y k
    rcases ht with eq|ht
    · subst t
      have p := project hd m
      obtain ⟨T,hT,r⟩ := periodic p scalar_bounds scalar_smooth scalar_odd
      obtain ⟨t,ht,lim⟩ := later (fun r => ⟪d,Q r⟫_ℝ) (continuous_iff_continuousAt.mpr fun i => (p.position i).continuousAt) _ hT r
      refine mem_closure_iff_seq_limit.mpr ⟨_,fun i => retime hd m ha (ht i).2 (ht i).1 hb,
        tendsto_const_nhds.prodMk_nhds (Tendsto.prodMk_nhds ?_ tendsto_const_nhds)⟩
      simpa using (tendsto_const_nhds (x := Q a)).add
        ((lim.sub (tendsto_const_nhds (x := ⟪d,Q a⟫_ℝ))).smul (tendsto_const_nhds (x := d)))
    · exact subset_closure ⟨_,⟨Q,V,t,m,ht,rfl,rfl,rfl⟩,hb⟩
  apply closure_mono
  rintro p ⟨k,⟨Q,V,t,m,ht,hx,hy,e⟩,hb⟩
  exact ⟨k,⟨Q,V,t,m,Or.inr ht,hx,hy,e⟩,hb⟩

theorem interval (hd : ⟪d,d⟫_ℝ = 1) (ha : 0 < a) :
    observation (pair d).force (insert a (Icc (a+√2*π) (a+2*π))) =
      observation (pair d).force (Icc (a+√2*π) (a+2*π)) := by
  apply redundant hd ha
  intro z _ T hT h
  refine ⟨fun _ => a+T,fun _ => ⟨⟨by linarith [hT.1],by linarith [hT.2]⟩,?_⟩,?_⟩
  · exact le_add_of_nonneg_right ((by positivity : 0 ≤ √2*π).trans hT.1)
  · simp only [h a]
    exact tendsto_const_nhds

def tail : Set ℝ := {t | ∃ n : ℕ, 0 < n ∧ t = 1 + n}

theorem integers (hd : ⟪d,d⟫_ℝ = 1) :
    observation (pair d).force (insert 1 tail) = observation (pair d).force tail := by
  apply redundant hd one_pos
  intro z hz T hT h
  obtain ⟨n,pos,lim⟩ := integer_return ((by positivity : 0 < √2*π).trans_le hT.1) 1 h hz
  exact ⟨fun i => 1+n i,fun i => ⟨⟨n i,pos i,rfl⟩,le_add_of_nonneg_right (by positivity)⟩,lim⟩

assert_kernel_only redundant
assert_kernel_only interval
assert_kernel_only integers
end TetraStereo.Engine.RingSaddle.Passage.Cycles
end
