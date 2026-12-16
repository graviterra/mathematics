import TetraStereo.Combinatorics.ShortTransportShape
import TetraStereo.Combinatorics.ShortTransportClosed
import TetraStereo.Combinatorics.ShortTransportChartNormalize

/-!
# Exact lattice tests using normalized prime-field configurations

For a size above the two elementary lower bounds, every prime-field
witness can be replaced by one using at most 3(m-6) free entries.
The qualitative theorem supplies an auxiliary prime of our choice.
Only the target characteristic has to clear the numerical cutoff.
-/
namespace Zakharov.Transport
open Short EmptySimplexPacking
variable {p q m k r : ℕ}

def Normal (m r : ℕ) : Prop :=
  ∀ (q : ℕ) [Fact q.Prime], 2^1048576 < q → m ≤ weak q 5 →
    restricted (ZMod q) m r

theorem of_hollow [Fact p.Prime] (hp : 2^1048576 < p) (lo : 2 ≤ m) (hi : m ≤ 126)
    {X : Fin m → Fin 5 → ZMod p} (hx : Hollow p X)
    {u : Fin r → ZMod p} (h : Entries X u) : restricted (ZMod p) m r := by
  letI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr lo
  obtain ⟨T,ht⟩ := prime_tree hx (by simpa using hi : Fintype.card (Fin m) ≤ 126)
    (Last.cost_lt (d := 4) le_rfl hp)
  exact ⟨T,X,u,ht,h⟩

theorem normal (lb : Link.base < m) (hi : m ≤ 126) : Normal m (3*(m-6)) := by
  intro q _ hq hw
  have lo : 42 < m := lt_of_le_of_lt (le_max_left _ _) lb
  obtain ⟨X,hx,u,hu⟩ := normalized_base hq lb hw
  exact of_hollow (u := u) hq (by omega) hi hx hu

theorem normal_135 (lb : Link.base < m) (hi : m ≤ 53) : Normal m 135 := by
  intro q _ hq hw
  have lo : 42 < m := lt_of_le_of_lt (le_max_left _ _) lb
  obtain ⟨X,hx,u,hu⟩ := normalized_135 hq lb hw hi
  exact of_hollow (u := u) hq (by omega) (by omega) hx hu

theorem restricted.upper [Fact p.Prime] (hp : height (depth k) < p)
    (hk : r ≤ k) (lo : 2 ≤ m) (hi : m ≤ 126)
    (h : restricted (AlgebraicClosure (ZMod p)) m r) : m ≤ L 5 := by
  obtain ⟨T,X,u,hx,hu⟩ := h
  obtain ⟨F,f,g,c,Y,tr,v,hv⟩ := finite_entries X u hu
  have hF : restricted F m r := ⟨T,Y,v,tr.fit T le_rfl id hx,hv⟩
  have hQ := restricted.switch (faithful_prime F hp) (faithful_zero (AlgebraicClosure ℚ) _) hk hF
  exact algebraic_upper stable_five lo hi hQ.feasible

private theorem auxiliary (a b c : ℕ) : ∃ q, q.Prime ∧ a ≤ q ∧ b < q ∧ c < q := by
  obtain ⟨q,h,pr⟩ := Nat.exists_infinite_primes (a+b+c+1)
  exact ⟨q,pr,by omega,by omega,by omega⟩

theorem Normal.closed [Fact p.Prime] (a : Normal m r)
    (hp : height (depth k) < p) (hk : r ≤ k) (lo : 2 ≤ m) (hi : m ≤ 126) :
    restricted (AlgebraicClosure (ZMod p)) m r ↔ m ≤ L 5 := by
  refine ⟨restricted.upper hp hk lo hi,fun h => ?_⟩
  obtain ⟨M,hM⟩ := stable_five
  obtain ⟨q,pr,big,hl,hq⟩ := auxiliary M (2^1048576) (height (depth k))
  letI : Fact q.Prime := ⟨pr⟩
  exact restricted.switch (faithful_prime (ZMod q) hq)
    (faithful_prime (AlgebraicClosure (ZMod p)) hp) hk
    (a q hl (h.trans (hM q big pr).ge))

theorem Normal.upper [Fact p.Prime] (a : Normal m r)
    (hp : height (depth k) < p) (h0 : 2^1048576 < p) (hk : r ≤ k)
    (lo : 2 ≤ m) (hi : m ≤ 126) (hw : m ≤ weak p 5) : m ≤ L 5 := by
  have h := restricted.switch (faithful_prime (ZMod p) hp)
    (faithful_zero (AlgebraicClosure ℚ) _) hk (a p h0 hw)
  exact algebraic_upper stable_five lo hi h.feasible

theorem threshold_43 [Fact p.Prime]
    (hp : height (depth 111) < p) (h0 : 2^1048576 < p) :
    L 5 = 42 ↔ weak p 4 ≤ 21 ∧ ¬ restricted (AlgebraicClosure (ZMod p)) 43 111 := by
  rw [Last.four h0]
  have low := edel
  have h : 2 * L 4 ≤ L 5 := dimension_step 4
  clear h0
  by_cases b : L 4 ≤ 21
  · have hn := normal (m := 43) (by unfold Link.base; omega) (by decide)
    have test : restricted (AlgebraicClosure (ZMod p)) 43 111 ↔ 43 ≤ L 5 :=
      hn.closed hp le_rfl (by decide) (by decide)
    rw [test]
    omega
  · exact iff_of_false (by intro h5; omega) (fun h => b h.1)

assert_kernel_only normal
assert_kernel_only normal_135
assert_kernel_only restricted.upper
assert_kernel_only Normal.closed
assert_kernel_only Normal.upper
assert_kernel_only threshold_43
#print axioms Zakharov.Transport.threshold_43
end Zakharov.Transport
