import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefMultiCorrection
import TetraStereo.Engine.RingRotorRefOrderRadial

/-! # Exact mechanical refocusing from finitely many position derivatives -/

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


variable {L : Set ℝ} {t₀ : ℝ} {r : ℕ}

abbrev splitField (I : ι → Finset ℝ) (e : ι → ℝ → Bond X Y) (H : X →L[ℝ] X)
    (hh : H.toLinearMap.IsSymmetric) :=
  mixed_split (Finset.univ.sigma I) (fun p => e p.1 p.2) H hh

theorem certifyCore [Nontrivial Y] (p : PairTests J)
    (he : Valid J I e) (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (hl : t₀ ∈ L) (hn : t₀ ≠ 0) (hr : Oriented I e K f r)
    (hj : ∀ t ∈ L, SamePositionsOrder (2*r)
      (posMap (splitField I e H hh).complete |t|) (posMap (splitField K f P hp).complete |t|)) :
    observation (field I e H) L = observation (field K f P) L ∧ Same I e K f := by
  have a := splitField I e H hh
  have b := splitField K f P hp
  have af := mixed_analytic (Finset.univ.sigma I) (fun p => e p.1 p.2) H
  have ag := mixed_analytic (Finset.univ.sigma K) (fun p => f p.1 p.2) P
  have c := mixed_cubic (Finset.univ.sigma I) (fun p => e p.1 p.2) H
  have g := mixed_cubic (Finset.univ.sigma K) (fun p => f p.1 p.2) P
  have ho := mixed_odd (Finset.univ.sigma I) (fun p => e p.1 p.2) H
  obtain ⟨hw,ph⟩ := a.resonance_of_order b c g af ag hl hn hj
  have eq : quiet (H+det I e) (det I e) L = quiet (P+det K f) (det K f) L := by
    rw [quiet_eq_span a.symm hl hn,quiet_eq_span b.symm hl hn]
    exact hw


  have hd := delta_smooth I e H K f P
  have hi := delta_init I e H K f P
  have hs := delta_step I e H K f P
  have terms := c.order_terms a af b.complete ag b.work g.still ho hl hn hj hd hi hs
  have same : Same I e K f := by
    refine recover p he hf hr (W := quiet (H+det I e) (det I e) L) (H := H) (P := P)
      (fun d hd' => ⟨quiet_dark hl hn hd',quiet_dark hl hn (eq ▸ hd')⟩)
      (fun j hj' => terms (j+1) (by omega)) ?_
    intro i hid ne
    obtain ⟨z,hz,w,hwz,hjz⟩ := c.visible_axis a hl hn (J i) hid ne
    exact ⟨z,hjz,c.order_radial a b af ag g.still ho hl hn hj hd hi hs (r+1)
      (by omega) (by omega) z w hwz hz⟩
  refine ⟨(a.spectral_iff b (subset_closure hl) hn).mpr
    ⟨hw,same.nonlinear he hf H P,fun x => ?_,ph⟩,same⟩
  have hm := terms 0 (by omega) x
  rw [delta_linear,same.linear he hf,quiet_eq_span a.symm hl hn] at hm
  exact hm


/-- Only atoms carrying excess reference mass count toward the bound. -/
theorem certify [Nontrivial Y] (p : PairTests J)
    (he : Valid J I e) (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (hl : t₀ ∈ L) (hn : t₀ ≠ 0) (hr : ∀ i, (excess I e K f i).card ≤ r)
    (hj : ∀ t ∈ L, SamePositionsOrder (4*r)
      (posMap (splitField I e H hh).complete |t|) (posMap (splitField K f P hp).complete |t|)) :
    observation (field I e H) L = observation (field K f P) L ∧ Same I e K f := by
  rw [show 4*r = 2*(2*r) by omega] at hj
  exact certifyCore p he hf hh hp hl hn (fun i => balance (hr i)) hj

theorem induced (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (ho : observation (field I e H) L = observation (field K f P) L) (m : ℕ) :
    ∀ t ∈ L, SamePositionsOrder m (posMap (splitField I e H hh).complete |t|)
      (posMap (splitField K f P hp).complete |t|) := by
  intro t ht
  have a := splitField I e H hh
  have b := splitField K f P hp
  have ha : |t| ∈ AddSubgroup.closure L := by
    have hm := AddSubgroup.subset_closure ht
    rcases le_total 0 t with h₁|h₁
    · rwa [abs_of_nonneg h₁]
    · rw [abs_of_nonpos h₁]
      exact (AddSubgroup.closure L).neg_mem hm
  have hv := (a.generated_iff b.complete b.regular b.work).mp ho |t| (subset_closure ha)
  unfold posMap
  rw [hv]
  exact ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem positions_excess [Nontrivial Y] (p : PairTests J)
    (he : Valid J I e) (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (hl : t₀ ∈ L) (hn : t₀ ≠ 0) (hr : ∀ i, (excess I e K f i).card ≤ r) :
    observation (field I e H) L = observation (field K f P) L ↔
      ∀ t ∈ L, SamePositionsOrder (4*r)
        (posMap (splitField I e H hh).complete |t|) (posMap (splitField K f P hp).complete |t|) :=
  ⟨fun ho => induced hh hp ho _,fun hj => (certify p he hf hh hp hl hn hr hj).1⟩


/-- The sharp one-sided cutoff with no scale cap on the rival. -/
theorem positions [Nontrivial Y] (p : PairTests J)
    (he : Valid J I e) (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (hl : t₀ ∈ L) (hn : t₀ ≠ 0) (hr : ∀ i, (I i).card ≤ r) :
    observation (field I e H) L = observation (field K f P) L ↔
      ∀ t ∈ L, SamePositionsOrder (4*r)
        (posMap (splitField I e H hh).complete |t|) (posMap (splitField K f P hp).complete |t|) :=
  positions_excess p he hf hh hp hl hn fun i => (Finset.card_filter_le _ _).trans (hr i)

/-- No numerical bound on either support is required to identify the profiles
from equality of the pooled observations. -/
theorem identify [Nontrivial Y] (p : PairTests J) (he : Valid J I e) (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (hl : t₀ ∈ L) (hn : t₀ ≠ 0)
    (ho : observation (field I e H) L = observation (field K f P) L) :
    I = K ∧ ∀ i, ∀ u ∈ I i, weight (e i u) = weight (f i u) := by
  let r := ∑ i, (excess I e K f i).card
  have hr (i : ι) : (excess I e K f i).card ≤ r :=
    Finset.single_le_sum (f := fun j => (excess I e K f j).card)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  exact (certify p he hf hh hp hl hn hr (induced hh hp ho _)).2

assert_kernel_only certifyCore
assert_kernel_only certify
assert_kernel_only induced
assert_kernel_only positions_excess
assert_kernel_only positions
assert_kernel_only identify
end TetraStereo.Engine.RingSaddle.Passage.Multi
end
