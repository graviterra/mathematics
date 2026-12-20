import TetraStereo.Combinatorics.FairBridgeTransport

/-! # One pair at each accuracy controls every sufficiently close pair

The input is a sequence of special pairs with distances tending to zero.
Its supports and mismatch rates can change arbitrarily. In particular,
there is no assumed continuity in the mismatch rate.
-/
namespace Graviterra.FairBridge
open Fintype SignedOrbit SignedSelection GridMetric Filter Topology
open scoped Classical
noncomputable section
variable {S : Rules} (h : Output S)

theorem compare {s t : Finset ℕ} {f g : Cube s → Bool} {u v : Cube t → Bool}
    {l m p q : Label} (a : Reads l f) (b : Reads m g) (x : Reads p u) (y : Reads q v)
    (small : rate u v ≤ 1/2) (le : rate f g ≤ 2 * rate u v) :
    dist h l m ≤ 2 * dist h p q := by
  obtain ⟨i,hi⟩ := Infinite.exists_notMem_finset (s ∪ t)
  let r := insert i (s ∪ t)
  have sr : s ⊆ r := Finset.subset_union_left.trans (Finset.subset_insert _ _)
  have tr : t ⊆ r := Finset.subset_union_right.trans (Finset.subset_insert _ _)
  have extra : (r \ s).Nonempty := ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,
    fun e => hi (Finset.mem_union_left _ e)⟩⟩
  have hw : (0:ℝ) < card (Cube r) := by exact_mod_cast Fintype.card_pos
  apply endpoint h (a.padTo sr) (b.padTo sr) (x.padTo tr) (y.padTo tr) _ _
    (pad_even sr a.fair b.fair extra)
  · have d := (pad_rate tr u v).le.trans small
    rw [rate,div_le_div_iff₀ hw (by norm_num),one_mul, mul_comm] at d
    exact_mod_cast d
  · have d := (pad_rate sr f g).le.trans (le.trans
      (mul_le_mul_of_nonneg_left (pad_rate tr u v).symm.le (by norm_num)))
    rw [rate,rate,← mul_div_assoc,div_le_div_iff_of_pos_right hw] at d
    exact_mod_cast d

def Sparse : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (t : Finset ℕ) (u v : Cube t → Bool) (p q : Label),
    Reads p u ∧ Reads q v ∧ 0 < rate u v ∧ rate u v ≤ 1/2 ∧ dist h p q < ε

theorem modulus (b : Sparse h) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {s : Finset ℕ} {f g : Cube s → Bool} {l m : Label},
      Reads l f → Reads m g → rate f g ≤ δ → dist h l m < ε := by
  obtain ⟨_,_,_,_,_,a,d,k,p,r⟩ := b (ε/2) (half_pos he)
  refine ⟨_,mul_pos (by norm_num : (0:ℝ) < 2) k,fun x y w => ?_⟩
  exact (compare h x y a d p w).trans_lt (by linarith only [r])

/-- Exactly one oriented pair at each selector scale, with the bound
from the two-control calculation. No pair-comparison axiom. -/
def SparseBounds : Prop :=
  ∀ k : ℕ, 0 < k → ∃ (s : Finset ℕ) (u v : Cube s → Bool) (p q : Label),
    Reads p u ∧ Reads q v ∧ rate u v = 1/(16:ℝ)^k ∧ (2:ℝ)^k * dist h p q ^ 2 ≤ 256

theorem bound {k : ℕ} (hk : 0 < k) (b : SparseBounds h)
    {s : Finset ℕ} {f g : Cube s → Bool} {l m : Label} (a : Reads l f) (d : Reads m g)
    (small : rate f g ≤ 2/(16:ℝ)^k) :
    (2:ℝ)^k * dist h l m ^ 2 ≤ 1024 := by
  obtain ⟨_,_,_,p,q,u,v,e,r⟩ := b k hk
  have hr : (2:ℝ) ≤ 16^k := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [pow_succ]
    linarith [one_le_pow₀ (show (1:ℝ) ≤ 16 by norm_num) (n := j)]
  have w := compare h a d u v (by rw [e];exact one_div_le_one_div_of_le (by norm_num) hr)
    (by rw [e,← mul_div_assoc,mul_one];exact small)
  have z := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (show 0 ≤ dist h l m from Real.sqrt_nonneg _) w 2)
    (by positivity : 0 ≤ (2:ℝ)^k)
  linarith only [z,r]

theorem sparse_of_bounds (b : SparseBounds h) : Sparse h := by
  intro ε pos
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (256/ε^2) (show (1:ℝ) < 2 by norm_num)
  obtain ⟨s,u,v,p,q,r,t,e,d⟩ := b (n+1) (by omega)
  refine ⟨s,u,v,p,q,r,t,by rw [e];positivity,?_,?_⟩
  · rw [e]
    apply one_div_le_one_div_of_le (by norm_num)
    rw [pow_succ]
    linarith [one_le_pow₀ (show (1:ℝ) ≤ 16 by norm_num) (n := n)]
  have large := (div_lt_iff₀ (by positivity : 0 < ε^2)).mp hn
  by_contra! k
  have e2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos.le k 2)
    (by positivity : 0 ≤ (2:ℝ)^(n+1))
  rw [pow_succ] at d e2
  linarith only [large,d,e2]

#print axioms compare
#print axioms modulus
#print axioms bound
#print axioms sparse_of_bounds
end
end Graviterra.FairBridge
