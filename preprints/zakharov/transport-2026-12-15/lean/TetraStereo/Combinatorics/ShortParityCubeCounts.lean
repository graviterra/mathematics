import TetraStereo.Combinatorics.ShortParityCubeLines

/-! # How a congruence on lines controls the two tetrahedra of a cube

The six midpoints of the edges of each tetrahedron are the six axis sites.
Weights 2 on vertices and 1 on midpoints count every site twice when adding
the two tetrahedra. The rigid bound on one tetrahedron follows by adding
its four triangular inequalities. No search over fourteen masses is needed.
-/

namespace Zakharov.ParityCube
open Cover

private theorem pair_cost {a b x : ℕ} (ha : a ≤ 4) (hb : b ≤ 4) (hx : x ≤ limit a b) :
    x ≤ 4 ∧ a+b+x ≤ 9 ∧ (a+b+x = 9 → a%3 = b%3) := by
  unfold limit at hx
  split at hx <;> omega

private theorem triangle {a b c x y z : ℕ} (ha : a ≤ 4) (hb : b ≤ 4) (hc : c ≤ 4)
    (hx : x ≤ limit a b) (hy : y ≤ limit a c) (hz : z ≤ limit b c) :
    4*(a+b+c) + 3*(x+y+z) ≤ 63 ∧
    (4*(a+b+c) + 3*(x+y+z) = 63 → a+b+c = 9) := by
  obtain ⟨h1,h2,h3⟩ := pair_cost ha hb hx
  obtain ⟨h4,h5,h6⟩ := pair_cost ha hc hy
  obtain ⟨h7,h8,h9⟩ := pair_cost hb hc hz
  by_cases h : a+b+c = 7 ∨ a+b+c = 8
  · have hne : ¬(a%3 = b%3 ∧ b%3 = c%3) := by omega
    have hsum : 2*(a+b+c) + (x+y+z) ≤ 25 := by omega
    clear h3 h6 h9 hne
    omega
  clear h3 h6 h9
  omega

theorem tetrahedron {a b c d x y z u v w : ℕ}
    (ha : a ≤ 4) (hb : b ≤ 4) (hc : c ≤ 4) (hd : d ≤ 4)
    (hx : x ≤ limit a b) (hy : y ≤ limit a c) (hz : z ≤ limit a d)
    (hu : u ≤ limit b c) (hv : v ≤ limit b d) (hw : w ≤ limit c d) :
    2*(a+b+c+d)+(x+y+z+u+v+w) ≤ 42 ∧
    (2*(a+b+c+d)+(x+y+z+u+v+w) = 42 →
      a=3 ∧ b=3 ∧ c=3 ∧ d=3 ∧ x=3 ∧ y=3 ∧ z=3 ∧ u=3 ∧ v=3 ∧ w=3) := by
  obtain ⟨h1,e1⟩ := triangle ha hb hc hx hy hu
  obtain ⟨h2,e2⟩ := triangle ha hb hd hx hz hv
  obtain ⟨h3,e3⟩ := triangle ha hc hd hy hz hw
  obtain ⟨h4,e4⟩ := triangle hb hc hd hu hv hw
  constructor
  · linarith only [h1,h2,h3,h4]
  intro he
  have s1 := e1 (by linarith only [he,h2,h3,h4,h1])
  have s2 := e2 (by linarith only [he,h1,h3,h4,h2])
  have s3 := e3 (by linarith only [he,h1,h2,h4,h3])
  have s4 := e4 (by linarith only [he,h1,h2,h3,h4])
  have h : a=3 ∧ b=3 ∧ c=3 ∧ d=3 := by omega
  rcases h with ⟨rfl,rfl,rfl,rfl⟩
  have hlim : limit 3 3 = 3 := by decide
  rw [hlim] at hx hy hz hu hv hw
  omega

assert_kernel_only tetrahedron
end Zakharov.ParityCube
