import TetraStereo.Combinatorics.SpatTwelveBase

namespace Zakharov.Family.SpatialLift.Twelve
open Ten ModelFilter
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

private theorem weights {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 : ℤ}
    (tot : x0+x1+x2+x3+x4+x5+x6+x7+x8+x9+x10+x11+x12+x13+x14+x15+x16+x17+x18+x19+x20+x21+x22 = 19)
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
    (n18 : 0 ≤ x18)
    (n19 : 0 ≤ x19)
    (n20 : 0 ≤ x20)
    (n21 : 0 ≤ x21)
    (n22 : 0 ≤ x22)
    (c0 : x0 ≤ 2)
    (c1 : x1 ≤ 2)
    (c2 : x2 ≤ 2)
    (c3 : x3 ≤ 2)
    (c4 : x4 ≤ 2)
    (c5 : x6 ≤ 2)
    (c6 : x7 ≤ 2)
    (c7 : x8 ≤ 2)
    (c8 : x9 ≤ 2)
    (c9 : x10 ≤ 2)
    (c10 : x11 ≤ 2)
    (c11 : x12 ≤ 2)
    (c12 : x13 ≤ 2)
    (c13 : x14 ≤ 2)
    (c14 : x16 ≤ 2)
    (c15 : x17 ≤ 2)
    (c16 : x18 ≤ 2)
    (c17 : x19 ≤ 2)
    (c18 : x20 ≤ 2)
    (c19 : x21 ≤ 2)
    (c20 : x22 ≤ 2)
    (c21 : x0+x3+x5+x6 ≤ 4)
    (c22 : x1+x8+x13+x17 ≤ 4)
    (c23 : x2+x4+x5 ≤ 4)
    (c24 : x2+x8+x12 ≤ 4)
    (c25 : x2+x10+x15 ≤ 4)
    (c26 : x2+x13+x19 ≤ 4)
    (c27 : x3+x9+x14+x18+x20 ≤ 4)
    (c28 : x6+x11+x14+x16 ≤ 4)
    (c29 : x6+x15+x20+x22 ≤ 4)
    (c30 : x7+x9+x11 ≤ 4)
    (c31 : x11+x18+x21 ≤ 4)
    (c32 : x0+x1+x2+x3+x4+x5+x6 ≤ 9)
    (c33 : x0+x1+x2+x7+x8+x12+x13+x16+x17+x19+x21+x22 ≤ 9)
    (c34 : x0+x3+x5+x6+x7+x9+x11+x12+x14+x15+x16+x18+x19+x20+x21+x22 ≤ 9)
    (c35 : x2+x6+x10+x15+x17+x20+x22 ≤ 9)
    (m0 : x0+x3+x5+x6+x7+x9+x11+x12+x14+x15+x16+x18+x19+x20+x21+x22 = 9 → 3 ∣ x7+x9+x11+2*x12+2*x14+2*x15+3*x16+3*x18+4*x19+4*x20+5*x21+6*x22)
    (m1 : x0+x3+x5+x6+x7+x9+x11+x12+x14+x15+x16+x18+x19+x20+x21+x22 = 9 → 3 ∣ x3+2*x5+3*x6+x9+2*x11+x14+2*x15+x18+x20)
    (m2 : x0+x1+x2+x7+x8+x12+x13+x16+x17+x19+x21+x22 = 9 → 3 ∣ x1+2*x2+x8+x13+x17)
    (m3 : x0+x1+x2+x3+x4+x5+x6 = 9 → 3 ∣ x1+2*x2+x4)
    (m4 : x2+x6+x10+x15+x17+x20+x22 = 9 → 3 ∣ 2*x2+x10+x17)
    : Source [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22] := by
  have nine : x0+x3+x5+x6+x7+x9+x11+x12+x14+x15+x16+x18+x19+x20+x21+x22 = 9 := by clear * - tot c34 c9 c22 c23 n5; omega
  have hb : x1+x8+x13+x17 = 4 := by clear * - tot c34 c9 c22 c23 n5; omega
  have fixed : x2=2 ∧ x4=2 ∧ x10=2 ∧ x5=0 ∧ x15=0 := by clear * - tot c34 c9 c22 c23 c2 c4 n5 n15 c25; omega
  have ha : x0+x7+x12+x16+x19+x21+x22 ≤ 2 := by clear * - fixed hb c33 m2; omega
  have hc : x3+x9+x14+x18+x20 ≤ 4 := by clear * - c27; omega
  have pts : x6=2 ∧ x11=1 ∧ x0+x7+x12+x16+x19+x21+x22=2 ∧ x3+x9+x14+x18+x20=4 := by
    have base : (x0+x7+x12+x16+x19+x21+x22)+(x3+x9+x14+x18+x20)+x6+x11=9 := by clear * - nine fixed; omega
    have md := m1 nine
    have dm : 3 ∣ (x3+x9+x14+x18+x20)+2*x11+3*x6 := by
      clear * - md fixed
      convert md using 1
      omega
    clear * - dm base ha hc c5 c10
    omega
  have aa := inA ⟨n0,c0⟩ ⟨n7,c6⟩ ⟨n12,c11⟩ ⟨n16,c14⟩ ⟨n19,c17⟩ ⟨n21,c19⟩ ⟨n22,c20⟩ pts.2.2.1
  have ab := inB ⟨n1,c1⟩ ⟨n8,c7⟩ ⟨n13,c12⟩ ⟨n17,c15⟩ hb
  have ac' := inC ⟨n3,c3⟩ ⟨n9,c8⟩ ⟨n14,c13⟩ ⟨n18,c16⟩ ⟨n20,c18⟩ pts.2.2.2
  refine ⟨_,aa,_,ac',?_,_,ab,?_,?_⟩
  · have mx := m0 nine
    clear * - mx fixed pts c28 c30 c31
    simp only [ac,decide_eq_true_eq]
    refine ⟨by omega,by omega,by omega,?_⟩
    convert mx using 1
    omega
  · clear * - c21 c24 c26 c29 c32 c35 fixed pts m3 m4 n1 n17 c1 c15
    simp only [abc,decide_eq_true_eq]
    omega
  · rcases fixed with ⟨rfl,rfl,rfl,rfl,rfl⟩
    obtain ⟨rfl,rfl,_⟩ := pts
    rfl

theorem source {Y : Data} (mem : ∀ i, Y i ∈ model11) (h : CutRules Y) :
    Source (hist Y model11) := by
  have tot := sum19 mem [(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),(1,13),(1,14),(1,15),(1,16),(1,17),(1,18),(1,19),(1,20),(1,21),(1,22)] (by decide +kernel)
  have c0 := capacity mem h ⟨0,1,1,![0,0,0],![![],![],![]],[![]]⟩
    2 [(1,0)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c1 := capacity mem h ⟨0,1,1,![0,0,1],![![],![],![]],[![]]⟩
    2 [(1,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c2 := capacity mem h ⟨0,1,1,![0,0,2],![![],![],![]],[![]]⟩
    2 [(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c3 := capacity mem h ⟨0,1,1,![0,1,0],![![],![],![]],[![]]⟩
    2 [(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c4 := capacity mem h ⟨0,1,1,![0,1,1],![![],![],![]],[![]]⟩
    2 [(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c5 := capacity mem h ⟨0,1,1,![0,3,0],![![],![],![]],[![]]⟩
    2 [(1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c6 := capacity mem h ⟨0,1,1,![1,0,0],![![],![],![]],[![]]⟩
    2 [(1,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c7 := capacity mem h ⟨0,1,1,![1,0,1],![![],![],![]],[![]]⟩
    2 [(1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c8 := capacity mem h ⟨0,1,1,![1,1,0],![![],![],![]],[![]]⟩
    2 [(1,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c9 := capacity mem h ⟨0,1,1,![1,1,1],![![],![],![]],[![]]⟩
    2 [(1,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c10 := capacity mem h ⟨0,1,1,![1,2,0],![![],![],![]],[![]]⟩
    2 [(1,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c11 := capacity mem h ⟨0,1,1,![2,0,0],![![],![],![]],[![]]⟩
    2 [(1,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c12 := capacity mem h ⟨0,1,1,![2,0,1],![![],![],![]],[![]]⟩
    2 [(1,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c13 := capacity mem h ⟨0,1,1,![2,1,0],![![],![],![]],[![]]⟩
    2 [(1,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c14 := capacity mem h ⟨0,1,1,![3,0,0],![![],![],![]],[![]]⟩
    2 [(1,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c15 := capacity mem h ⟨0,1,1,![3,0,1],![![],![],![]],[![]]⟩
    2 [(1,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c16 := capacity mem h ⟨0,1,1,![3,1,0],![![],![],![]],[![]]⟩
    2 [(1,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c17 := capacity mem h ⟨0,1,1,![4,0,0],![![],![],![]],[![]]⟩
    2 [(1,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c18 := capacity mem h ⟨0,1,1,![4,1,0],![![],![],![]],[![]]⟩
    2 [(1,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c19 := capacity mem h ⟨0,1,1,![5,0,0],![![],![],![]],[![]]⟩
    2 [(1,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c20 := capacity mem h ⟨0,1,1,![6,0,0],![![],![],![]],[![]]⟩
    2 [(1,22)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c21 := capacity mem h ⟨1,1,1,![0,0,0],![![0],![1],![0]],[![0],![1],![2],![3]]⟩
    4 [(1,0),(1,3),(1,5),(1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c22 := capacity mem h ⟨1,1,1,![0,0,1],![![1],![0],![0]],[![0],![1],![2],![3]]⟩
    4 [(1,1),(1,8),(1,13),(1,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c23 := capacity mem h ⟨1,1,1,![0,0,2],![![0],![1],![-1]],[![0],![1],![2]]⟩
    4 [(1,2),(1,4),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c24 := capacity mem h ⟨1,1,1,![0,0,2],![![1],![0],![-1]],[![0],![1],![2]]⟩
    4 [(1,2),(1,8),(1,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c25 := capacity mem h ⟨1,1,1,![0,0,2],![![1],![1],![-1]],[![0],![1],![2]]⟩
    4 [(1,2),(1,10),(1,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c26 := capacity mem h ⟨1,1,2,![0,0,4],![![2],![0],![-1]],[![0],![2],![4]]⟩
    4 [(1,2),(1,13),(1,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c27 := capacity mem h ⟨1,1,1,![0,1,0],![![1],![0],![0]],[![0],![1],![2],![3],![4]]⟩
    4 [(1,3),(1,9),(1,14),(1,18),(1,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c28 := capacity mem h ⟨1,1,1,![0,3,0],![![1],![-1],![0]],[![0],![1],![2],![3]]⟩
    4 [(1,6),(1,11),(1,14),(1,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c29 := capacity mem h ⟨1,1,2,![0,6,0],![![2],![-1],![0]],[![0],![2],![4],![6]]⟩
    4 [(1,6),(1,15),(1,20),(1,22)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c30 := capacity mem h ⟨1,1,1,![1,0,0],![![0],![1],![0]],[![0],![1],![2]]⟩
    4 [(1,7),(1,9),(1,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c31 := capacity mem h ⟨1,1,2,![2,4,0],![![2],![-1],![0]],[![0],![2],![4]]⟩
    4 [(1,11),(1,18),(1,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c32 := capacity mem h ⟨2,1,-1,![0,0,0],![![0,0],![0,1],![1,0]],[![0,0],![-1,0],![-2,0],![0,-1],![-1,-1],![0,-2],![0,-3]]⟩
    9 [(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c33 := capacity mem h ⟨2,1,-1,![0,0,0],![![0,1],![0,0],![1,0]],[![0,0],![-1,0],![-2,0],![0,-1],![-1,-1],![0,-2],![-1,-2],![0,-3],![-1,-3],![0,-4],![0,-5],![0,-6]]⟩
    9 [(1,0),(1,1),(1,2),(1,7),(1,8),(1,12),(1,13),(1,16),(1,17),(1,19),(1,21),(1,22)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c34 := capacity mem h ⟨2,1,-1,![0,0,0],![![0,1],![1,0],![0,0]],[![0,0],![-1,0],![-2,0],![-3,0],![0,-1],![-1,-1],![-2,-1],![0,-2],![-1,-2],![-2,-2],![0,-3],![-1,-3],![0,-4],![-1,-4],![0,-5],![0,-6]]⟩
    9 [(1,0),(1,3),(1,5),(1,6),(1,7),(1,9),(1,11),(1,12),(1,14),(1,15),(1,16),(1,18),(1,19),(1,20),(1,21),(1,22)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c35 := capacity mem h ⟨2,1,-3,![0,0,-6],![![0,1],![3,1],![-2,-1]],[![0,0],![-3,0],![0,-3],![0,-6],![3,-9],![3,-12],![6,-18]]⟩
    9 [(1,2),(1,6),(1,10),(1,15),(1,17),(1,20),(1,22)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m0 := moment mem h ![0,0,1] 0 0 [(1,0),(1,3),(1,5),(1,6),(1,7),(1,9),(1,11),(1,12),(1,14),(1,15),(1,16),(1,18),(1,19),(1,20),(1,21),(1,22)] [(1,7),(1,9),(1,11),(2,12),(2,14),(2,15),(3,16),(3,18),(4,19),(4,20),(5,21),(6,22)]
    (by decide +kernel) (by decide +kernel)
  have m1 := moment mem h ![0,0,1] 0 1 [(1,0),(1,3),(1,5),(1,6),(1,7),(1,9),(1,11),(1,12),(1,14),(1,15),(1,16),(1,18),(1,19),(1,20),(1,21),(1,22)] [(1,3),(2,5),(3,6),(1,9),(2,11),(1,14),(2,15),(1,18),(1,20)]
    (by decide +kernel) (by decide +kernel)
  have m2 := moment mem h ![0,1,0] 0 2 [(1,0),(1,1),(1,2),(1,7),(1,8),(1,12),(1,13),(1,16),(1,17),(1,19),(1,21),(1,22)] [(1,1),(2,2),(1,8),(1,13),(1,17)]
    (by decide +kernel) (by decide +kernel)
  have m3 := moment mem h ![1,0,0] 0 2 [(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6)] [(1,1),(2,2),(1,4)]
    (by decide +kernel) (by decide +kernel)
  have m4 := moment mem h ![1,2,3] 6 2 [(1,2),(1,6),(1,10),(1,15),(1,17),(1,20),(1,22)] [(2,2),(1,10),(1,17)]
    (by decide +kernel) (by decide +kernel)
  simp only [ModelFilter.dot,one_mul,add_zero,← add_assoc] at *
  have res := weights tot (nonneg model11 Y 0) (nonneg model11 Y 1) (nonneg model11 Y 2) (nonneg model11 Y 3) (nonneg model11 Y 4) (nonneg model11 Y 5) (nonneg model11 Y 6) (nonneg model11 Y 7) (nonneg model11 Y 8) (nonneg model11 Y 9) (nonneg model11 Y 10) (nonneg model11 Y 11) (nonneg model11 Y 12) (nonneg model11 Y 13) (nonneg model11 Y 14) (nonneg model11 Y 15) (nonneg model11 Y 16) (nonneg model11 Y 17) (nonneg model11 Y 18) (nonneg model11 Y 19) (nonneg model11 Y 20) (nonneg model11 Y 21) (nonneg model11 Y 22) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31 c32 c33 c34 c35 m0 m1 m2 m3 m4
  exact res
assert_kernel_only source
end Zakharov.Family.SpatialLift.Twelve
