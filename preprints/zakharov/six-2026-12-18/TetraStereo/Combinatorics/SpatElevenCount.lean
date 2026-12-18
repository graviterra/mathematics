import TetraStereo.Combinatorics.LiftZRest
/-! Eight population vectors exhaust the mass-19 lifts in model 11. -/
namespace Zakharov.Family.SpatialLift.Eleven
open ModelFilter Ten
def weights : List (List ℤ) := [
  [0, 0, 2, 2, 2, 2, 0, 0, 2, 1, 2, 1, 2, 0, 0, 1, 0, 2],
  [0, 0, 2, 2, 2, 2, 0, 0, 2, 0, 2, 1, 2, 1, 0, 1, 0, 2],
  [0, 0, 2, 2, 2, 2, 0, 0, 2, 1, 2, 0, 1, 2, 0, 1, 0, 2],
  [1, 0, 2, 2, 2, 2, 0, 0, 2, 0, 2, 1, 2, 0, 0, 2, 0, 1],
  [1, 0, 2, 2, 2, 2, 0, 0, 2, 0, 2, 0, 1, 2, 0, 2, 0, 1],
  [2, 0, 2, 2, 1, 2, 0, 0, 2, 1, 2, 1, 2, 0, 0, 2, 0, 0],
  [2, 0, 2, 2, 1, 2, 0, 0, 2, 0, 2, 1, 2, 1, 0, 2, 0, 0],
  [2, 0, 2, 2, 1, 2, 0, 0, 2, 1, 2, 0, 1, 2, 0, 2, 0, 0]]
set_option maxHeartbeats 4000000 in
private theorem arithmetic {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 : ℤ}
    (tot : x0+x1+x2+x3+x4+x5+x6+x7+x8+x9+x10+x11+x12+x13+x14+x15+x16+x17 = 19)
    (n0 : 0 ≤ x0)
    (n1 : 0 ≤ x1)
    (n2 : 0 ≤ x2)
    (n3 : 0 ≤ x3)
    (n4 : 0 ≤ x4)
    (n5 : 0 ≤ x5)
    (n6 : 0 ≤ x6)
    (n7 : 0 ≤ x7)
    (n8 : 0 ≤ x8)
    (n9 : 0 ≤ x9)
    (n10 : 0 ≤ x10)
    (n11 : 0 ≤ x11)
    (n12 : 0 ≤ x12)
    (n13 : 0 ≤ x13)
    (n14 : 0 ≤ x14)
    (n15 : 0 ≤ x15)
    (n16 : 0 ≤ x16)
    (n17 : 0 ≤ x17)
    (c0 : x0 ≤ 2)
    (c1 : x2 ≤ 2)
    (c2 : x3 ≤ 2)
    (c3 : x4 ≤ 2)
    (c4 : x5 ≤ 2)
    (c5 : x7 ≤ 2)
    (c6 : x8 ≤ 2)
    (c7 : x9 ≤ 2)
    (c8 : x10 ≤ 2)
    (c9 : x11 ≤ 2)
    (c10 : x12 ≤ 2)
    (c11 : x13 ≤ 2)
    (c12 : x15 ≤ 2)
    (c13 : x17 ≤ 2)
    (c14 : x0+x4+x11 ≤ 4)
    (c15 : x1+x2+x3 ≤ 4)
    (c16 : x3+x5+x6 ≤ 4)
    (c17 : x3+x8+x14 ≤ 4)
    (c18 : x3+x10+x16 ≤ 4)
    (c19 : x4+x9+x15 ≤ 4)
    (c20 : x7+x9+x11+x12+x13 ≤ 4)
    (c21 : x0+x1+x2+x3+x7+x8+x14+x17 ≤ 9)
    (c22 : x0+x1+x4+x6+x7+x9+x11+x12+x13+x14+x15+x16+x17 ≤ 9)
    (m0 : x0+x1+x4+x6+x7+x9+x11+x12+x13+x14+x15+x16+x17 = 9 → 3 ∣ x1+x4+x6+2*x7+2*x9+2*x11+2*x12+2*x13+3*x14+3*x15+3*x16+4*x17)
    (m1 : x0+x1+x4+x6+x7+x9+x11+x12+x13+x14+x15+x16+x17 = 9 → 3 ∣ x4+2*x6+x9+2*x11+3*x12+4*x13+x15+2*x16)
    (m2 : x0+x1+x2+x3+x7+x8+x14+x17 = 9 → 3 ∣ x2+2*x3+x8)
    (m3 : x5+x8+x11+x15+x17 = 9 → 3 ∣ x5+2*x11+x15)
    : [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17] ∈ weights := by
  have p0 : x0+x1+x4+x6+x7+x9+x11+x12+x13+x14+x15+x16+x17 = 9 := by omega
  have ux := m0 p0
  have uy := m1 p0
  have z : x1 = 0 ∧ x2 = 2 ∧ x3 = 2 ∧ x5 = 2 ∧ x6 = 0 ∧ x8 = 2 ∧
      x10 = 2 ∧ x14 = 0 ∧ x16 = 0 := by omega
  have cap : x0+x7+x17 ≤ 2 := by omega
  have low : 3 ≤ x4+x9+x15 ∧ 3 ≤ x7+x9+x11+x12+x13 := by omega
  have gap : x7+x9 ≤ 1 := by omega
  have A : x0+x17 = 2 := by
    by_contra! out
    have gt : x4=2 ∧ x15=2 ∧ x9=0 ∧ x0+x17=1 ∧ x7+x11+x12+x13=4 := by omega
    have gt' : 3 ∣ 16+4*x17 := by
      rw [show 16+4*x17 = x1+x4+x6+2*x7+2*x9+2*x11+2*x12+2*x13+3*x14+3*x15+3*x16+4*x17 by omega]
      exact ux
    omega
  have z7 : x7 = 0 := by omega
  have sx : 3 ∣ 22-4*x0-x4+x15 := by
    rw [show 22-4*x0-x4+x15 = x1+x4+x6+2*x7+2*x9+2*x11+2*x12+2*x13+3*x14+3*x15+3*x16+4*x17 by omega]
    exact ux
  have sy : 3 ∣ x4+x15+x9-x11+x13 := by
    have yy := dvd_sub uy (dvd_mul_right (3:ℤ) (x11+x12+x13))
    convert yy using 1
    omega
  have sum : 3 ≤ x4+x15 := by omega
  have formula : 1-x0 = x4-x15 := by
    clear * - sx n0 c0 c3 c12 sum
    interval_cases x0 <;> omega
  have xor : (x0=0 ∧ x4=2 ∧ x15=1) ∨ (x0=1 ∧ x4=2 ∧ x15=2 ∧ x9=0) ∨ (x0=2 ∧ x4=1 ∧ x15=2) := by
    clear * - formula c0 n0 c3 c12 sum c19 n9
    interval_cases x0 <;> omega
  have match0 : x0 + x4 ≥ 3 ∨ (x0 = 0 ∧ x15 = 1) := by omega
  have c11' : x11 ≤ 1 := by omega
  clear * - c11' n11 n0 c0 n13 c11 A sy z p0 z7 xor c10 n9 n12 gap
  interval_cases x0 <;> interval_cases x13
  · have e : x4 = 2 ∧ x9 = 1 ∧ x11 = 1 ∧ x12 = 2 ∧ x15 = 1 ∧ x17 = 2 := by omega
    rcases e with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    rcases z with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    subst x7
    decide +kernel
  · have e : x4 = 2 ∧ x9 = 0 ∧ x11 = 1 ∧ x12 = 2 ∧ x15 = 1 ∧ x17 = 2 := by by_cases h : x11 = 0 <;> omega
    rcases e with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    rcases z with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    subst x7
    decide +kernel
  · have e : x4 = 2 ∧ x9 = 1 ∧ x11 = 0 ∧ x12 = 1 ∧ x15 = 1 ∧ x17 = 2 := by omega
    rcases e with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    rcases z with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    subst x7
    decide +kernel
  · have e : x4 = 2 ∧ x9 = 0 ∧ x11 = 1 ∧ x12 = 2 ∧ x15 = 2 ∧ x17 = 1 := by omega
    rcases e with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    rcases z with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    subst x7
    decide +kernel
  · exfalso; omega
  · have e : x4 = 2 ∧ x9 = 0 ∧ x11 = 0 ∧ x12 = 1 ∧ x15 = 2 ∧ x17 = 1 := by omega
    rcases e with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    rcases z with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    subst x7
    decide +kernel
  · have e : x4 = 1 ∧ x9 = 1 ∧ x11 = 1 ∧ x12 = 2 ∧ x15 = 2 ∧ x17 = 0 := by omega
    rcases e with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    rcases z with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    subst x7
    decide +kernel
  · have e : x4 = 1 ∧ x9 = 0 ∧ x11 = 1 ∧ x12 = 2 ∧ x15 = 2 ∧ x17 = 0 := by by_cases h : x11 = 0 <;> omega
    rcases e with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    rcases z with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    subst x7
    decide +kernel
  · have e : x4 = 1 ∧ x9 = 1 ∧ x11 = 0 ∧ x12 = 1 ∧ x15 = 2 ∧ x17 = 0 := by omega
    rcases e with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    rcases z with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    subst x7
    decide +kernel
set_option maxHeartbeats 4000000 in
theorem profiles {Y : Data} (mem : ∀ i, Y i ∈ model10) (h : CutRules Y) :
    (List.range 18).map (counts model10 Y) ∈ weights := by
  have tot := sum19 mem [(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),(1,13),(1,14),(1,15),(1,16),(1,17)] (by decide +kernel)
  have c0 := capacity mem h ⟨0,1,1,![0,0,0],![![],![],![]],[![]]⟩
    2 [(1,0)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c1 := capacity mem h ⟨0,1,1,![1,0,1],![![],![],![]],[![]]⟩
    2 [(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c2 := capacity mem h ⟨0,1,1,![1,0,2],![![],![],![]],[![]]⟩
    2 [(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c3 := capacity mem h ⟨0,1,1,![1,1,0],![![],![],![]],[![]]⟩
    2 [(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c4 := capacity mem h ⟨0,1,1,![1,1,1],![![],![],![]],[![]]⟩
    2 [(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c5 := capacity mem h ⟨0,1,1,![2,0,0],![![],![],![]],[![]]⟩
    2 [(1,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c6 := capacity mem h ⟨0,1,1,![2,0,1],![![],![],![]],[![]]⟩
    2 [(1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c7 := capacity mem h ⟨0,1,1,![2,1,0],![![],![],![]],[![]]⟩
    2 [(1,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c8 := capacity mem h ⟨0,1,1,![2,1,1],![![],![],![]],[![]]⟩
    2 [(1,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c9 := capacity mem h ⟨0,1,1,![2,2,0],![![],![],![]],[![]]⟩
    2 [(1,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c10 := capacity mem h ⟨0,1,1,![2,3,0],![![],![],![]],[![]]⟩
    2 [(1,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c11 := capacity mem h ⟨0,1,1,![2,4,0],![![],![],![]],[![]]⟩
    2 [(1,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c12 := capacity mem h ⟨0,1,1,![3,1,0],![![],![],![]],[![]]⟩
    2 [(1,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c13 := capacity mem h ⟨0,1,1,![4,0,0],![![],![],![]],[![]]⟩
    2 [(1,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c14 := capacity mem h ⟨1,1,1,![0,0,0],![![1],![1],![0]],[![0],![1],![2]]⟩
    4 [(1,0),(1,4),(1,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c15 := capacity mem h ⟨1,1,1,![1,0,0],![![0],![0],![1]],[![0],![1],![2]]⟩
    4 [(1,1),(1,2),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c16 := capacity mem h ⟨1,1,1,![1,0,2],![![0],![1],![-1]],[![0],![1],![2]]⟩
    4 [(1,3),(1,5),(1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c17 := capacity mem h ⟨1,1,1,![1,0,2],![![1],![0],![-1]],[![0],![1],![2]]⟩
    4 [(1,3),(1,8),(1,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c18 := capacity mem h ⟨1,1,1,![1,0,2],![![1],![1],![-1]],[![0],![1],![2]]⟩
    4 [(1,3),(1,10),(1,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c19 := capacity mem h ⟨1,1,1,![1,1,0],![![1],![0],![0]],[![0],![1],![2]]⟩
    4 [(1,4),(1,9),(1,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c20 := capacity mem h ⟨1,1,1,![2,0,0],![![0],![1],![0]],[![0],![1],![2],![3],![4]]⟩
    4 [(1,7),(1,9),(1,11),(1,12),(1,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c21 := capacity mem h ⟨2,1,1,![0,0,0],![![1,1],![0,0],![0,1]],[![0,0],![1,0],![0,1],![-1,2],![2,0],![1,1],![3,0],![4,0]]⟩
    9 [(1,0),(1,1),(1,2),(1,3),(1,7),(1,8),(1,14),(1,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c22 := capacity mem h ⟨2,1,1,![0,0,0],![![1,1],![0,1],![0,0]],[![0,0],![1,0],![0,1],![-1,2],![2,0],![1,1],![0,2],![-1,3],![-2,4],![3,0],![2,1],![1,2],![4,0]]⟩
    9 [(1,0),(1,1),(1,4),(1,6),(1,7),(1,9),(1,11),(1,12),(1,13),(1,14),(1,15),(1,16),(1,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m0 := moment mem h ![0,0,1] 0 0 [(1,0),(1,1),(1,4),(1,6),(1,7),(1,9),(1,11),(1,12),(1,13),(1,14),(1,15),(1,16),(1,17)] [(1,1),(1,4),(1,6),(2,7),(2,9),(2,11),(2,12),(2,13),(3,14),(3,15),(3,16),(4,17)]
    (by decide +kernel) (by decide +kernel)
  have m1 := moment mem h ![0,0,1] 0 1 [(1,0),(1,1),(1,4),(1,6),(1,7),(1,9),(1,11),(1,12),(1,13),(1,14),(1,15),(1,16),(1,17)] [(1,4),(2,6),(1,9),(2,11),(3,12),(4,13),(1,15),(2,16)]
    (by decide +kernel) (by decide +kernel)
  have m2 := moment mem h ![0,1,0] 0 2 [(1,0),(1,1),(1,2),(1,3),(1,7),(1,8),(1,14),(1,17)] [(1,2),(2,3),(1,8)]
    (by decide +kernel) (by decide +kernel)
  have m3 := moment mem h ![1,1,2] 4 1 [(1,5),(1,8),(1,11),(1,15),(1,17)] [(1,5),(2,11),(1,15)]
    (by decide +kernel) (by decide +kernel)
  simp only [dot,one_mul,add_zero,← add_assoc] at *
  exact arithmetic tot (nonneg _ _ 0) (nonneg _ _ 1) (nonneg _ _ 2) (nonneg _ _ 3) (nonneg _ _ 4) (nonneg _ _ 5) (nonneg _ _ 6) (nonneg _ _ 7) (nonneg _ _ 8) (nonneg _ _ 9) (nonneg _ _ 10) (nonneg _ _ 11) (nonneg _ _ 12) (nonneg _ _ 13) (nonneg _ _ 14) (nonneg _ _ 15) (nonneg _ _ 16) (nonneg _ _ 17) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 m0 m1 m2 m3
assert_kernel_only profiles
end Zakharov.Family.SpatialLift.Eleven
