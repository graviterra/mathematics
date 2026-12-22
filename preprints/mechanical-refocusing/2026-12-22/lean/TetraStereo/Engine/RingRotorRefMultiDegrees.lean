import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefMultiCrossing
import TetraStereo.Engine.RingRotorRefSharpResult

/-! # Sharpness of every positive signing degree -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I : ι → Finset ℝ} {e : ι → ℝ → Bond X Y} {H : X →L[ℝ] X}
    {K : ι → Finset ℝ} {f : ι → ℝ → Bond X Y} {P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y}


theorem signed_zero {s : Finset ℝ} {u : ℝ} (hu : u ∈ s) : signed u s.toList = 0 := by
  rw [signed,List.prod_eq_zero_iff]
  exact List.mem_map.mpr ⟨u, Finset.mem_toList.mpr hu,sub_self u⟩

omit [Fintype ι] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem signed_all {n : ℕ} (hc : ∀ i, (I i ∪ K i).card ≤ n) :
    SignedBy I e K f n := by
  intro i
  let s := I i ∪ K i
  refine ⟨s.toList ++ List.replicate (n-s.card) 0, ?_, ?_⟩
  · simp only [List.length_append,Finset.length_toList,List.length_replicate]
    exact Nat.add_sub_of_le (hc i)
  intro u hu
  have z := signed_zero (s := s) hu
  simp only [signed,List.map_append,List.prod_append] at z ⊢
  rw [z,zero_mul,mul_zero]

omit [Fintype ι] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem signed_last {n : ℕ} (hc : ∀ i, (I i ∪ K i).card = n+1)
    (v : ℝ) (hv : ∀ i, v ∈ K i ∧ v ∉ I i ∧ ∀ u ∈ I i ∪ K i, u ≤ v) :
    SignedBy I e K f n := by
  intro i
  let s := I i ∪ K i
  obtain ⟨hk,hi,hm⟩ := hv i
  refine ⟨(s.erase v).toList, ?_, ?_⟩
  · have ha : v ∈ s := Finset.mem_union_right _ hk
    rw [Finset.length_toList,Finset.card_erase_of_mem ha,hc i]
    omega
  intro u hu
  by_cases a : u = v
  · subst u
    refine mul_nonneg (by simp [mass,hi,hk,(weight_pos _).le]) ?_
    apply List.prod_nonneg
    intro x hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    exact sub_nonneg.mpr (hm w (Finset.mem_of_mem_erase (Finset.mem_toList.mp hw)))
  rw [signed_zero (Finset.mem_erase.mpr ⟨a,hu⟩),mul_zero]

end TetraStereo.Engine.RingSaddle.Passage.Multi

namespace TetraStereo.Engine.RingSaddle.Passage.Sharp

open Set Filter Real Refocus MassCycle MassCycle.Square Endpoint
open scoped InnerProductSpace

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {n r : ℕ} {p q : RingData}


/-- The odd signing degrees need no dynamical cancellation. Choose the
orientation so that the largest node belongs to the second assignment. -/
theorem odd_data (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] (hr : 1 ≤ r) :
    ∃ p q : RingData, nodes p ≠ nodes q ∧ Agree (2*r-1) p q ∧
      Multi.SignedBy (nodes p) (atom (Y := Y) p) (nodes q) (atom q) (2*r-1) := by
  obtain ⟨g,_⟩ := grids r hr
  let s := g.E.nodes ∪ g.O.nodes
  have hc : s.card = 2*r := by
    rw [Finset.card_union_of_disjoint g.apart, g.e_card,g.o_card]; omega
  have ne : s.Nonempty := Finset.card_pos.mp (by omega)
  let v := s.max' ne
  have hv : v ∈ s := Finset.max'_mem s ne
  have hm : ∀ u ∈ s, u ≤ v := fun u hu => Finset.le_max' _ _ hu
  rcases Finset.mem_union.mp hv with he|ho
  · have hn : v ∉ g.O.nodes := Finset.disjoint_left.mp g.apart he
    refine ⟨fun _ => g.O,fun _ => g.E,fun h => hn ?_,fun _ j hj => (g.eq j hj).symm,
      Multi.signed_last (fun i => ?_) v (fun i => ⟨he,hn,?_⟩)⟩
    · have eq : g.O.nodes = g.E.nodes := congrFun h 0
      rwa [eq]
    · change (g.O.nodes ∪ g.E.nodes).card = _
      rw [Finset.union_comm,hc]
      omega
    · change ∀ u ∈ g.O.nodes ∪ g.E.nodes, u ≤ v
      rw [Finset.union_comm]
      exact hm
  · have hn : v ∉ g.E.nodes := Finset.disjoint_right.mp g.apart ho
    refine ⟨fun _ => g.E,fun _ => g.O,fun h => hn ?_,fun _ j hj => g.eq j hj,
      Multi.signed_last (fun i => hc.trans (by omega)) v (fun i => ⟨ho,hn,hm⟩)⟩
    have eq : g.E.nodes = g.O.nodes := congrFun h 0
    rwa [eq]


/-- The sign-polynomial criterion is sharp at each positive degree, not
only at the even degrees supplied by the sparsity corollary. -/
theorem signed_sharp [Nontrivial Y] (n : ℕ) (hn : 1 ≤ n) :
    ∃ p q : RingData,
      Multi.SignedBy (nodes p) (atom (Y := Y) p) (nodes q) (atom q) n ∧
      MatchAt (2*n+2) ((spec (Y := Y) p).atTime (2*π)) ((spec q).atTime (2*π)) ∧
      ¬ SamePositionsOrder (2*n) (posMap (spec (Y := Y) p) (2*π))
        (posMap (spec q) (2*π)) ∧
      observation (force (Y := Y) p) {2*π} ≠ observation (force q) {2*π} := by
  rcases Nat.even_or_odd n with ⟨r,hr⟩|⟨s,hs⟩
  · obtain ⟨p,q,a,b,_,full,_,diff,_,obs⟩ := sharpness (Y := Y) r (by omega)
    rw [show 2*n = 4*r by omega]
    refine ⟨p,q,Multi.signed_all ?_,full,diff,obs⟩
    intro i
    exact (Finset.card_union_le _ _).trans (by have := a i; have := b i; omega)
  · obtain ⟨p,q,h,ag,hc⟩ := odd_data Y (r := s+1) (by omega)
    rw [show 2*(s+1)-1 = n by omega] at ag hc
    have ht : 0 < 2*π := by positivity
    have ht' := Set.mem_singleton (2*π)
    have d := surveys_differ (Y := Y) h ht' ht.ne'
    refine ⟨p,q,hc,?_,?_,d⟩
    · intro i hi
      have e := (spec (Y := Y) p).atTime_sub_isBigO (spec q) (regular p) (regular q)
        (stationary p) (stationary q) (contact ag) ht.le
      exact analytic_jet_eq_of_isBigO ((spec p).analytic_atTime (analytic p) _)
        ((spec q).analytic_atTime (analytic q) _) e i (by omega)
    · intro eq
      have z : (0 : Positions 4 Y →L[ℝ] Positions 4 Y).toLinearMap.IsSymmetric :=
        by intro a b; simp
      apply d
      apply (Multi.positions_signed (Exchange.tested Y) (valid p) (valid q) z z ht' ht.ne' hc).mpr
      intro t ht₀
      rw [Set.mem_singleton_iff.mp ht₀, abs_of_pos ht]
      exact eq

assert_kernel_only odd_data
assert_kernel_only signed_sharp
end TetraStereo.Engine.RingSaddle.Passage.Sharp
end

