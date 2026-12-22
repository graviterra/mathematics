import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefGraphTwins

/-! # Uniform recovery classification for the complete bipartite graph -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage
open Set Refocus Generic MeasureTheory
open scoped Topology InnerProductSpace


namespace Twin
open Network ExchangeLaw Sum Tuning
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {c f σ : α → ℝ} {d g τ : β → ℝ} {M a b w u v h r δ Δ : ℝ}

def lone (p : α × β → Stretch) : Prop :=
  {i | ∀ j, ¬ 0 < (p (i,j)).rest}.Subsingleton ∨
  {j | ∀ i, ¬ 0 < (p (i,j)).rest}.Subsingleton

omit [Fintype α] [DecidableEq α] in
theorem contrast {s : Set α} (h : ¬s.Subsingleton) :
    ∃ i j, i ∈ s ∧ j ∈ s ∧ i ≠ j := by
  unfold Set.Subsingleton at h
  push Not at h
  obtain ⟨i,hi,j,hj,ne⟩ := h
  exact ⟨i,j,hi,hj,ne⟩

theorem signs {s : Set α} (h : ¬s.Subsingleton) :
    ∃ σ : α → ℝ, (∑ i, σ i = 0) ∧ (∃ i, σ i ≠ 0) ∧ ∀ i, i ∉ s → σ i = 0 := by
  obtain ⟨i,j,hi,hj,ne⟩ := contrast h
  refine ⟨fun k => (if k = i then 1 else 0) - (if k = j then 1 else 0),?_,⟨i,?_⟩,?_⟩
  · simp [Finset.sum_sub_distrib]
  · simp [ne]
  · intro k hk
    simp [show k ≠ i from fun e => hk (e.symm ▸ hi),show k ≠ j from fun e => hk (e.symm ▸ hj)]

variable (hc : ∀ i, 0 < c i) (hd : ∀ j, 0 < d j) (p : α × β → Stretch)

theorem rivals [Nontrivial Y] (hh : 0 < h) (ha : ∃ a, 0 < (p a).rest) (ht : ¬lone p) :
    ∃ q r : α × β → Stretch, (∀ i, (q i).a = (p i).a ∧ (r i).a = (p i).a ∧
      (q i).k * (q i).rest = (p i).k * (p i).rest ∧ (r i).k * (r i).rest = (p i).k * (p i).rest ∧
      (0 < (q i).rest ↔ 0 < (p i).rest) ∧ (0 < (r i).rest ↔ 0 < (p i).rest)) ∧
      Stretch.force ((net hc hd).edge Y) q ≠ Stretch.force ((net hc hd).edge Y) r ∧
      observation (Stretch.force ((net hc hd).edge Y) q) {h} =
        observation (Stretch.force ((net hc hd).edge Y) r) {h} := by
  obtain ⟨l,r⟩ := not_or.mp ht
  obtain ⟨σ,hs,hx,hl⟩ := signs l
  obtain ⟨τ,hu,hy,hr⟩ := signs r
  have hi (i j) (he : 0 < (p (i,j)).rest) : σ i = 0 ∧ τ j = 0 :=
    ⟨hl i (fun k => k j he),hr j (fun k => k i he)⟩
  obtain ⟨⟨i,j⟩,e⟩ := ha
  exact twins hc hd p hh hi hs hu hx hy ⟨i,(hi i j e).1⟩ ⟨j,(hi i j e).2⟩

omit [Fintype α] [Fintype β] in
theorem linked : (net hc hd).Linked := by
  rintro ⟨i,j⟩ ⟨u,v⟩
  have e : (net hc hd).s (inl i) (i,v) ≠ 0 := by simp [Network.s,net]
  have f : (net hc hd).s (inr v) (u,v) ≠ 0 := by simp [Network.s,net]
  exact .tail (.single (b := (i,v)) (Or.inl e)) (Or.inr f)

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem sided : (net hc hd).Sided := fun i j => by simp [net]

theorem recover (ha : ∃ a, 0 < (p a).rest) (ht : lone p)
    {L M : Set ℝ} (hl : h ∈ closure L) (hn : h ≠ 0)
    {g : α × β → Y → Y} {V : Pos (α ⊕ β) Y → ℝ}
    (hv : Work (assembled ((net hc hd).edge Y) g) V)
    (he : observation (Stretch.force ((net hc hd).edge Y) p) L =
      observation (assembled ((net hc hd).edge Y) g) M)
    (i : α × β) (z : Y) : (p i).pull z - g i z = (p i).pull 0 - g i 0 := by
  let B := (net hc hd).bipartite Y (sided hc hd) (linked hc hd)
  apply B.one_side p ha hl hn hv he _ i z
  rcases ht with l|r
  · left
    rintro ⟨i,j⟩ ⟨a,b⟩ hi ha
    have e : i = a := l (fun z hz => (hi (i,z) hz).1 rfl) (fun z hz => (ha (a,z) hz).1 rfl)
    exact congrArg inl e
  · right
    rintro ⟨i,j⟩ ⟨a,b⟩ hi ha
    have e : j = b := r (fun z hz => (hi (z,j) hz).2 rfl) (fun z hz => (ha (z,b) hz).2 rfl)
    exact congrArg inr e

assert_kernel_only lone
assert_kernel_only contrast
assert_kernel_only signs
assert_kernel_only rivals
assert_kernel_only linked
assert_kernel_only sided
assert_kernel_only recover
end Twin
end TetraStereo.Engine.RingSaddle.Passage
end
