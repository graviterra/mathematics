import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefClockProjection
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Maps.Proper.Basic

/-!
# A closed family of locally unique times

Countably many rational windows suffice for the Baire argument. At a
generic base point every closed window containing a solution continues
to have a solution on a neighborhood. In a window of uniqueness the
absence of intervals then forces the selected time to be constant.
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

variable {R : X → ℝ → Prop} {D : Set X}

def shadow (R : X → ℝ → Prop) (K : Set ℝ) : Set X := {x | ∃ t ∈ K, R x t}

omit [InnerProductSpace ℝ X] in
theorem shadow_closed (hc : IsClosed {z : X × ℝ | R z.1 z.2}) (hk : IsCompact K) :
    IsClosed (shadow R K) := by
  letI := isCompact_iff_compactSpace.mp hk
  have eq : shadow R K = Prod.fst '' {p : X × K | R p.1 p.2} := by
    ext x
    constructor
    · rintro ⟨t,ht,e⟩
      exact ⟨(x,⟨t,ht⟩),e,rfl⟩
    · rintro ⟨⟨a,t⟩,hx,rfl⟩
      exact ⟨_,t.property,hx⟩
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ (hc.preimage
    (show Continuous (fun p : X × K => (p.1,(p.2 : ℝ))) by fun_prop))

omit [InnerProductSpace ℝ X] in
theorem constant_selection (hc : IsClosed {z : X × ℝ | R z.1 z.2}) (hk : IsCompact K)
    (hg : interior K = ∅) (hd : IsPreconnected D) (ha : D ⊆ shadow R K)
    (hu : ∀ x ∈ D, ∀ t ∈ K, ∀ s ∈ K, R x t → R x s → t = s)
    (hx : x ∈ D) (ht : t ∈ K) (hr : R x t)
    (hy : y ∈ D) (hs : s ∈ K) (hp : R y s) : t = s := by
  by_contra ne
  have distinct (x y : X) (t s : ℝ) (hx : x ∈ D) (ht : t ∈ K) (hr : R x t)
      (hy : y ∈ D) (hs : s ∈ K) (hp : R y s) (hlt : t < s) : False := by
    obtain ⟨c,⟨h1,h2⟩,hn⟩ := (interior_eq_empty_iff_dense_compl.mp hg).inter_open_nonempty
      _ isOpen_Ioo (nonempty_Ioo.mpr hlt)
    have cover : D ⊆ shadow R (K ∩ Iic c) ∪ shadow R (K ∩ Ici c) := by
      intro z hz
      obtain ⟨u,hk',e⟩ := ha hz
      rcases le_total u c with h|h
      · exact .inl ⟨u,⟨hk',h⟩,e⟩
      · exact .inr ⟨u,⟨hk',h⟩,e⟩
    obtain ⟨z,hz,⟨u,⟨ku,lu⟩,ru⟩,⟨v,⟨kv,lv⟩,rv⟩⟩ := isPreconnected_closed_iff.mp hd _ _
      (shadow_closed hc (hk.inter_right isClosed_Iic))
      (shadow_closed hc (hk.inter_right isClosed_Ici)) cover
      ⟨x,hx,t,⟨ht,h1.le⟩,hr⟩ ⟨y,hy,s,⟨hs,h2.le⟩,hp⟩
    have eq := hu z hz u ku v kv ru rv
    have eu : u = c := le_antisymm lu (eq.symm ▸ (show c ≤ v from lv))
    exact hn (eu ▸ ku)
  rcases lt_or_gt_of_ne ne with h|h
  · exact distinct x y t s hx ht hr hy hs hp h
  · exact distinct y x s t hy hs hp hx ht hr h

variable [FiniteDimensional ℝ X]

theorem select (hc : IsClosed {z : X × ℝ | R z.1 z.2}) (hk : IsCompact K)
    (hg : interior K = ∅) (hd : IsOpen D) (hne : D.Nonempty) (ha : D ⊆ shadow R K)
    (hu : ∀ x ∈ D, ∀ t ∈ K, R x t → ∃ U ∈ 𝓝 x, ∃ a b : ℝ, a < t ∧ t < b ∧
      ∀ y ∈ U, ∀ u ∈ Ioo a b, ∀ v ∈ Ioo a b, R y u → R y v → u = v) :
    ∃ t ∈ K, ∃ x, ∀ᶠ y in 𝓝 x, R y t := by
  let W (i : ℚ × ℚ) := K ∩ Icc (i.1 : ℝ) (i.2 : ℝ)
  have compact (i) : IsCompact (W i) := hk.inter_right isClosed_Icc
  have dense : Dense (⋂ i, (frontier (shadow R (W i)))ᶜ) :=
    dense_iInter_of_isOpen (fun _ => isClosed_frontier.isOpen_compl)
      (fun i => interior_eq_empty_iff_dense_compl.mp (interior_frontier (shadow_closed hc (compact i))))
  obtain ⟨x,hx,hb⟩ := dense.inter_open_nonempty _ hd hne
  obtain ⟨t,ht,hr⟩ := ha hx
  obtain ⟨U,hU,a,b,ha',hb',uniq⟩ := hu x hx t ht hr
  obtain ⟨l,hl,lt'⟩ := exists_rat_btwn ha'
  obtain ⟨r,tr,hbr⟩ := exists_rat_btwn hb'
  let i := (l,r)
  have tw : t ∈ W i := ⟨ht,lt'.le,tr.le⟩
  have hw : x ∈ interior (shadow R (W i)) := by
    rw [← self_diff_frontier]
    exact ⟨⟨t,tw,hr⟩,mem_iInter.mp hb i⟩
  obtain ⟨δ,hδ,ball⟩ := Metric.mem_nhds_iff.mp (inter_mem hU (mem_interior_iff_mem_nhds.mp hw))
  have sub : W i ⊆ Ioo a b := fun _ h => ⟨hl.trans_le h.2.1,lt_of_le_of_lt h.2.2 hbr⟩
  have empty : interior (W i) = ∅ := by
    apply Set.eq_empty_of_subset_empty
    rw [← hg]
    exact interior_mono inter_subset_left
  refine ⟨t,ht,x,?_⟩
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  obtain ⟨s,hs,e⟩ := (ball hy).2
  have eq := constant_selection hc (compact i) empty (convex_ball x δ).isPreconnected
    (fun _ h => (ball h).2)
    (fun z hz u hu' v hv' => uniq z (ball hz).1 u (sub hu') v (sub hv'))
    (Metric.mem_ball_self hδ) tw hr hy hs e
  exact eq.symm ▸ e

assert_kernel_only shadow
assert_kernel_only shadow_closed
assert_kernel_only constant_selection
assert_kernel_only select

end Clock

end TetraStereo.Engine.RingSaddle.Passage
end
