import TetraStereo.Combinatorics.FairBridgeControl

/-! # Intrinsic comparison and one canonical sequence

For the same mismatch rate, the entire two-bit table agrees after
padding. The canonical controlled flips therefore test the exact sparse
bound. Even without any convergence rate, vanishing of these distances
is equivalent to existence of arbitrarily close distinct binary questions.
-/
namespace Graviterra.FairBridge
open Fintype SignedOrbit SignedSelection GridMetric Filter Topology
open scoped Classical
noncomputable section
variable {S : Rules} (h : Output S)

theorem same_rate {s t : Finset ℕ} {f g : Cube s → Bool} {u v : Cube t → Bool}
    {l m p q : Label} (a : Reads l f) (b : Reads m g) (x : Reads p u) (y : Reads q v)
    (he : rate f g = rate u v) : dist h l m = dist h p q := by
  let r := s ∪ t
  have sr : s ⊆ r := Finset.subset_union_left
  have tr : t ⊆ r := Finset.subset_union_right
  have pos : (0 : ℝ) < card (Cube r) := by exact_mod_cast Fintype.card_pos
  have e := (pad_rate sr f g).trans (he.trans (pad_rate tr u v).symm)
  rw [rate,rate,div_left_inj' pos.ne'] at e
  obtain ⟨i,hi⟩ := match_pair _ _ _ _ (a.padTo sr).fair (b.padTo sr).fair
    (x.padTo tr).fair (y.padTo tr).fair (Nat.cast_injective e)
  have il := ((a.padTo sr).move (x.padTo tr).fair i (fun z => (hi z).1)).unique (x.padTo tr)
  have jm := ((b.padTo sr).move (y.padTo tr).fair i (fun z => (hi z).2)).unique (y.padTo tr)
  have d := renamed h (lift r i) l m
  rw [il,jm] at d
  exact d.symm

theorem single_gate (k : ℕ) :
    ∃ (s : Finset ℕ) (u v : Cube s → Bool) (p q : Label), Reads p u ∧ Reads q v ∧
      rate u v = 1/(16:ℝ)^k ∧ dist h p q = Real.sqrt (gap h k) :=
  ⟨_,_,_,_,_,wire_reads (live k) 1 none,wire_reads (live k) (switch k) none,
    (rate_pull _ _ _).trans (switch_rate k),rfl⟩

theorem nonneg (k : ℕ) : 0 ≤ gap h k := cost_nonneg _ _ _

theorem bounds_iff : SparseBounds h ↔ ControlBound h := by
  refine ⟨fun b k hk => ?_,bounds_of_controls h⟩
  obtain ⟨_,_,_,_,_,a,d,e,r⟩ := b k hk
  obtain ⟨_,_,_,_,_,p,q,z,m⟩ := single_gate h k
  rw [same_rate h a d p q (e.trans z.symm),m,Real.sq_sqrt (nonneg h k)] at r
  exact r

theorem rate_limit : Tendsto (fun k : ℕ => 1 / (16:ℝ)^k) atTop (𝓝 0) := by
  simp only [one_div]
  exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

theorem sparse_iff : Sparse h ↔ Tendsto (gap h) atTop (𝓝 0) := by
  constructor
  · intro b
    refine tendsto_order.mpr ⟨fun z hz => Eventually.of_forall fun k =>
      hz.trans_le (nonneg h k),fun ε he => ?_⟩
    obtain ⟨δ,d,w⟩ := modulus h b (Real.sqrt_pos.mpr he)
    filter_upwards [rate_limit.eventually (gt_mem_nhds d)] with k hk
    obtain ⟨_,_,_,_,_,p,q,z,m⟩ := single_gate h k
    exact (Real.sqrt_lt_sqrt_iff (nonneg h k)).mp (m ▸ w p q (z.le.trans hk.le))
  intro t ε he
  obtain ⟨k,hk,hr⟩ := ((t.eventually (gt_mem_nhds (show (0:ℝ) < ε^2 by positivity))).and
    (rate_limit.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))).exists
  obtain ⟨s,u,v,l,m,p,q,z,e⟩ := single_gate h k
  exact ⟨s,u,v,l,m,p,q,z.symm ▸ (by positivity : (0:ℝ) < 1 / 16^k),
    z.le.trans hr.le,e.trans_lt ((Real.sqrt_lt' he).mpr hk)⟩

#print axioms same_rate
#print axioms single_gate
#print axioms bounds_iff
#print axioms sparse_iff
end
end Graviterra.FairBridge
