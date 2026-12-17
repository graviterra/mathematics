import TetraStereo.Combinatorics.GeoSmallFace

/-!
# The tetrahedral obstruction for a full set of twenty-one labels

Charge a facet its mass plus the multiplicity at its center. A facet
missing all corners costs at most ten. Every other facet costs at most
eleven. At twenty-one labels there can be only one or two corner labels.
The profiles of two incident full faces must agree on the shared edge.
-/
namespace Zakharov.Small
open Face Finset
structure Weights where
  v : I → ℕ
  x : I → I → ℕ
  o : I → ℕ

namespace Weights
variable (W : Weights)

def F (a b c d : I) : Facet :=
  ⟨W.v a,W.x a b,W.x b a,W.v b,W.x a c,W.o d,W.x b c,W.x c a,W.x c b,W.v c⟩

def charge (a b c d : I) := (W.F a b c d).mass + W.o d

structure Exact : Prop where
  cap : ∀ i, W.o i ≤ 2
  good : ∀ a b c d, Distinct a b c d → Good (W.F a b c d)
  total : ∀ a b c d, Distinct a b c d →
    W.charge a b c d + W.charge a b d c + W.charge a c d b + W.charge b c d a =
      42 + (W.v a + W.v b + W.v c + W.v d)

private theorem order :
    ∃ a b c d, Distinct a b c d ∧ W.v b ≤ W.v a ∧ W.v c ≤ W.v b ∧ W.v d ≤ W.v b := by
  obtain ⟨a,_,ha⟩ := univ.exists_max_image W.v univ_nonempty
  have ne : (univ.erase a).Nonempty := by
    have diff : ∀ i : I, ∃ j : I, j ≠ i := by decide
    obtain ⟨j,h⟩ := diff a
    exact ⟨j,mem_erase.mpr ⟨h,mem_univ _⟩⟩
  obtain ⟨b,hb,h⟩ := (univ.erase a).exists_max_image W.v ne
  have ex : ∀ i j : I, i ≠ j → ∃ k l, Distinct i j k l := by unfold Distinct; decide
  obtain ⟨c,d,hd⟩ := ex a b (mem_erase.mp hb).1.symm
  exact ⟨a,b,c,d,hd,ha b (mem_univ _),h c (mem_erase.mpr ⟨hd.2.1.symm,mem_univ _⟩),
    h d (mem_erase.mpr ⟨hd.2.2.1.symm,mem_univ _⟩)⟩

variable {W} {a b c d : I}
theorem Exact.cost (H : W.Exact) (hd : Distinct a b c d) :
    W.charge a b c d ≤ 11 ∧
    (W.v a + W.v b + W.v c = 0 → W.charge a b c d ≤ 10) := by
  have h := H.good _ _ _ _ hd
  have le := h.cap
  have low := h.linear
  change (W.F a b c d).mass + 2*W.o d ≤ 12 + (W.v a + W.v b + W.v c) at low
  have := H.cap d
  unfold charge
  omega

theorem Exact.tight (H : W.Exact) (hd : Distinct a b c d) (hs : W.charge a b c d = 11) :
    (W.v a + W.v b + W.v c = 1 →
      Pair (W.x a b) (W.x b a) (W.x a c) (W.x c a) (W.x b c) (W.x c b)) ∧
    (W.v a + W.v b + W.v c = 2 →
      1 ≤ W.x a c + W.x c a ∧ W.x a c + W.x c a ≤ 2) := by
  have good := H.good _ _ _ _ hd
  have := good.cap
  have := H.cap d
  unfold charge at hs
  exact good.edge (by omega) (show W.o d = 2 by omega)

theorem impossible (H : W.Exact) : False := by
  obtain ⟨a,b,c,d,hd,ab,bc,bd⟩ := W.order
  have h2 : Distinct a b d c := by unfold Distinct at *; grind
  have h3 : Distinct a c d b := by unfold Distinct at *; grind
  have h4 : Distinct b c d a := by unfold Distinct at *; grind
  have total := H.total _ _ _ _ hd
  obtain ⟨s1,t1⟩ := H.cost hd
  obtain ⟨s2,t2⟩ := H.cost h2
  obtain ⟨s3,t3⟩ := H.cost h3
  obtain ⟨s4,t4⟩ := H.cost h4
  have A : W.v a = 1 := by omega
  have C : W.v c = 0 := by omega
  have D : W.v d = 0 := by omega
  have p := H.tight hd (by omega)
  have q := H.tight h3 (by omega)
  have r := q.1 (by omega)
  by_cases h : W.v b = 1
  · have e := p.2 (by omega)
    unfold Pair at r
    omega
  · have B : W.v b = 0 := by omega
    have u := p.1 (by omega)
    have v := (H.tight h2 (by omega)).1 (by omega)
    have low : 10 ≤ W.charge b c d a := by omega
    have cap := H.cap a
    simp only [F,Facet.mass,charge] at low
    unfold Pair at r u v
    omega

assert_kernel_only impossible
end Weights
end Zakharov.Small
