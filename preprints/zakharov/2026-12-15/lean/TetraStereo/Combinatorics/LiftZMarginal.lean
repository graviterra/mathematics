import TetraStereo.Combinatorics.LiftZUpper

/-! At the bottom of the pyramid each barycentric marginal has first
moment at least 11 and divisible by 3. Their sum is 36, so all are 12. -/
namespace Zakharov.Family.LiftZ
open Ten Finset Cover
variable {Y : Array}

def axis (k : Fin 3) (p : Point) : ℤ :=
  ![p 0,p 1,4-p 0-p 1-2*p 2] k
def pop (Y : Array) (k : Fin 3) (z u : ℤ) : ℤ :=
  ∑ i, if (Y i) 2 = z ∧ axis k (Y i) = u then 1 else 0

def Pattern (a b c d e : ℤ) :=
  a = 2 ∧ b = 4 ∧ ((c = 1 ∧ d = 2 ∧ e = 0) ∨ (c = 2 ∧ d = 0 ∧ e = 1))

def Ground (Y : Array) (k : Fin 3) :=
  Pattern (pop Y k 0 0) (pop Y k 0 1) (pop Y k 0 2) (pop Y k 0 3) (pop Y k 0 4)

def Upper (Y : Array) (k : Fin 3) :=
  pop Y k 1 0 = 4 ∧ pop Y k 1 1 = 4 ∧ pop Y k 1 2 = 1 ∧ pop Y k 2 0 = 2

private theorem moment12 {a b c d e : ℤ} (ha : a ≤ 2) (hb : b ≤ 4) (hc : c ≤ 2)
    (he : 0 ≤ e) (tot : a+b+c+d+e = 9) (div : 3 ∣ b+2*c+3*d+4*e) :
    12 ≤ b+2*c+3*d+4*e ∧ (b+2*c+3*d+4*e=12 → Pattern a b c d e) := by
  unfold Pattern
  by_cases e = 0 <;> omega

set_option maxHeartbeats 3500000 in
theorem profiles (h : CutRules Y) (mem : ∀ i, Y i ∈ model9) :
    ∀ k, Ground Y k ∧ Upper Y k := by
  obtain ⟨e1,e2,e4,e6,e10,e12,e16,e5,e15,e18,tot⟩ := fixed h mem
  have sum0 := moment mem h ![0,0,1] 0 0 [(1,0),(1,3),(1,5),(1,7),(1,8),(1,9),(1,11),(1,13),(1,14),(1,15),(1,17),(1,18),(1,19),(1,20),(1,21)] [(1,9),(1,11),(1,13),(1,14),(2,15),(2,17),(2,18),(3,19),(3,20),(4,21)] (by decide +kernel) (by decide +kernel)
  have sum1 := moment mem h ![0,0,1] 0 1 [(1,0),(1,3),(1,5),(1,7),(1,8),(1,9),(1,11),(1,13),(1,14),(1,15),(1,17),(1,18),(1,19),(1,20),(1,21)] [(1,3),(2,5),(3,7),(4,8),(1,11),(2,13),(3,14),(1,17),(2,18),(1,20)] (by decide +kernel) (by decide +kernel)
  have p0 := capacity mem h ⟨2,1,-1,![0,0,0],![![0,0],![0,1],![1,0]],[![0,0],![-1,0],![-2,0],![0,-1],![-1,-1],![0,-2],![-1,-2],![0,-3],![0,-4]]⟩ 9 [(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have z0 := moment mem h ![1,0,0] 0 2 [(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8)] [(1,1),(2,2),(1,4),(1,6)] (by decide +kernel) (by decide +kernel)
  have b0 := capacity mem h ⟨1,1,1,![1,0,0],![![0],![1],![0]],[![0],![1],![2],![3]]⟩ 4 [(1,9),(1,11),(1,13),(1,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c0 := capacity mem h ⟨0,1,1,![2,1,0],![![],![],![]],[![]]⟩ 2 [(1,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have f0 := nonneg Y 21
  have p1 := capacity mem h ⟨2,1,-1,![0,0,0],![![0,1],![0,0],![1,0]],[![0,0],![-1,0],![-2,0],![0,-1],![-1,-1],![0,-2],![-1,-2],![0,-3],![0,-4]]⟩ 9 [(1,0),(1,1),(1,2),(1,9),(1,10),(1,15),(1,16),(1,19),(1,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have z1 := moment mem h ![0,1,0] 0 2 [(1,0),(1,1),(1,2),(1,9),(1,10),(1,15),(1,16),(1,19),(1,21)] [(1,1),(2,2),(1,10),(1,16)] (by decide +kernel) (by decide +kernel)
  have b1 := capacity mem h ⟨1,1,1,![0,1,0],![![1],![0],![0]],[![0],![1],![2],![3]]⟩ 4 [(1,3),(1,11),(1,17),(1,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c1 := capacity mem h ⟨0,1,1,![1,2,0],![![],![],![]],[![]]⟩ 2 [(1,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have f1 := nonneg Y 8
  have p2 := capacity mem h ⟨2,1,-2,![0,0,-4],![![0,1],![2,1],![-1,-1]],[![0,0],![-2,0],![-4,0],![0,-2],![-2,-2],![2,-4],![0,-4],![2,-6],![4,-8]]⟩ 9 [(1,2),(1,6),(1,8),(1,12),(1,14),(1,16),(1,18),(1,20),(1,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have z2 := moment mem h ![1,1,2] 4 2 [(1,2),(1,6),(1,8),(1,12),(1,14),(1,16),(1,18),(1,20),(1,21)] [(2,2),(1,6),(1,12),(1,16)] (by decide +kernel) (by decide +kernel)
  have b2 := capacity mem h ⟨1,1,1,![0,3,0],![![1],![-1],![0]],[![0],![1],![2],![3]]⟩ 4 [(1,7),(1,13),(1,17),(1,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c2 := capacity mem h ⟨0,1,1,![1,1,0],![![],![],![]],[![]]⟩ 2 [(1,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have f2 := nonneg Y 0
  simp only [ModelFilter.dot,one_mul,add_zero,← add_assoc] at *
  have l0 : w Y 0+w Y 3+w Y 5+w Y 7+w Y 8 ≤ 2 := by
    clear * - e1 e2 e4 e6 e10 e12 e16 p0 z0
    omega
  have m0 := moment12 (c:=w Y 15+w Y 17+w Y 18) (d:=w Y 19+w Y 20) l0 b0 (by omega) f0 (by omega) (by omega)
  have l1 : w Y 0+w Y 9+w Y 15+w Y 19+w Y 21 ≤ 2 := by
    clear * - e1 e2 e4 e6 e10 e12 e16 p1 z1
    omega
  have m1 := moment12 (c:=w Y 5+w Y 13+w Y 18) (d:=w Y 7+w Y 14) l1 b1 (by omega) f1 (by omega) (by omega)
  have l2 : w Y 8+w Y 14+w Y 18+w Y 20+w Y 21 ≤ 2 := by
    clear * - e1 e2 e4 e6 e10 e12 e16 p2 z2
    omega
  have m2 := moment12 (c:=w Y 5+w Y 11+w Y 15) (d:=w Y 3+w Y 9) l2 b2 (by omega) f2 (by omega) (by omega)
  intro k
  fin_cases k
  · change Ground Y 0 ∧ Upper Y 0
    have g00 : w Y 0+w Y 3+w Y 5+w Y 7+w Y 8 = pop Y 0 0 0 := by
      simpa only [ModelFilter.dot,one_mul,add_zero,← add_assoc,pop] using equation mem [(1,0),(1,3),(1,5),(1,7),(1,8)] (fun p => if p 2 = 0 ∧ axis 0 p = 0 then 1 else 0) (by decide +kernel)
    have g01 : w Y 9+w Y 11+w Y 13+w Y 14 = pop Y 0 0 1 := by
      simpa only [ModelFilter.dot,one_mul,add_zero,← add_assoc,pop] using equation mem [(1,9),(1,11),(1,13),(1,14)] (fun p => if p 2 = 0 ∧ axis 0 p = 1 then 1 else 0) (by decide +kernel)
    have g02 : w Y 15+w Y 17+w Y 18 = pop Y 0 0 2 := by
      simpa only [ModelFilter.dot,one_mul,add_zero,← add_assoc,pop] using equation mem [(1,15),(1,17),(1,18)] (fun p => if p 2 = 0 ∧ axis 0 p = 2 then 1 else 0) (by decide +kernel)
    have g03 : w Y 19+w Y 20 = pop Y 0 0 3 := by
      simpa only [ModelFilter.dot,one_mul,add_zero,← add_assoc,pop] using equation mem [(1,19),(1,20)] (fun p => if p 2 = 0 ∧ axis 0 p = 3 then 1 else 0) (by decide +kernel)
    have g04 : w Y 21 = pop Y 0 0 4 := by
      simpa only [ModelFilter.dot,one_mul,add_zero,← add_assoc,pop] using equation mem [(1,21)] (fun p => if p 2 = 0 ∧ axis 0 p = 4 then 1 else 0) (by decide +kernel)
    have g10 : w Y 1+w Y 4+w Y 6 = pop Y 0 1 0 := by
      simpa only [ModelFilter.dot,one_mul,add_zero,← add_assoc,pop] using equation mem [(1,1),(1,4),(1,6)] (fun p => if p 2 = 1 ∧ axis 0 p = 0 then 1 else 0) (by decide +kernel)
    have g11 : w Y 10+w Y 12 = pop Y 0 1 1 := by
      simpa only [ModelFilter.dot,one_mul,add_zero,← add_assoc,pop] using equation mem [(1,10),(1,12)] (fun p => if p 2 = 1 ∧ axis 0 p = 1 then 1 else 0) (by decide +kernel)
    have g12 : w Y 16 = pop Y 0 1 2 := by
      simpa only [ModelFilter.dot,one_mul,add_zero,← add_assoc,pop] using equation mem [(1,16)] (fun p => if p 2 = 1 ∧ axis 0 p = 2 then 1 else 0) (by decide +kernel)
    have g20 : w Y 2 = pop Y 0 2 0 := by
      simpa only [ModelFilter.dot,one_mul,add_zero,← add_assoc,pop] using equation mem [(1,2)] (fun p => if p 2 = 2 ∧ axis 0 p = 0 then 1 else 0) (by decide +kernel)
    unfold Ground Upper
    rw [← g00, ← g01, ← g02, ← g03, ← g04, ← g10, ← g11, ← g12, ← g20]
    exact ⟨m0.2 (by omega),by omega⟩
  · change Ground Y 1 ∧ Upper Y 1
    have g00 : w Y 0+w Y 9+w Y 15+w Y 19+w Y 21 = pop Y 1 0 0 := by
      simpa only [ModelFilter.dot,one_mul,add_zero,← add_assoc,pop] using equation mem [(1,0),(1,9),(1,15),(1,19),(1,21)] (fun p => if p 2 = 0 ∧ axis 1 p = 0 then 1 else 0) (by decide +kernel)
    have g01 : w Y 3+w Y 11+w Y 17+w Y 20 = pop Y 1 0 1 := by
      simpa only [ModelFilter.dot,one_mul,add_zero,← add_assoc,pop] using equation mem [(1,3),(1,11),(1,17),(1,20)] (fun p => if p 2 = 0 ∧ axis 1 p = 1 then 1 else 0) (by decide +kernel)
    have g02 : w Y 5+w Y 13+w Y 18 = pop Y 1 0 2 := by
      simpa only [ModelFilter.dot,one_mul,add_zero,← add_assoc,pop] using equation mem [(1,5),(1,13),(1,18)] (fun p => if p 2 = 0 ∧ axis 1 p = 2 then 1 else 0) (by decide +kernel)
    have g03 : w Y 7+w Y 14 = pop Y 1 0 3 := by
      simpa only [ModelFilter.dot,one_mul,add_zero,← add_assoc,pop] using equation mem [(1,7),(1,14)] (fun p => if p 2 = 0 ∧ axis 1 p = 3 then 1 else 0) (by decide +kernel)
    have g04 : w Y 8 = pop Y 1 0 4 := by
      simpa only [ModelFilter.dot,one_mul,add_zero,← add_assoc,pop] using equation mem [(1,8)] (fun p => if p 2 = 0 ∧ axis 1 p = 4 then 1 else 0) (by decide +kernel)
    have g10 : w Y 1+w Y 10+w Y 16 = pop Y 1 1 0 := by
      simpa only [ModelFilter.dot,one_mul,add_zero,← add_assoc,pop] using equation mem [(1,1),(1,10),(1,16)] (fun p => if p 2 = 1 ∧ axis 1 p = 0 then 1 else 0) (by decide +kernel)
    have g11 : w Y 4+w Y 12 = pop Y 1 1 1 := by
      simpa only [ModelFilter.dot,one_mul,add_zero,← add_assoc,pop] using equation mem [(1,4),(1,12)] (fun p => if p 2 = 1 ∧ axis 1 p = 1 then 1 else 0) (by decide +kernel)
    have g12 : w Y 6 = pop Y 1 1 2 := by
      simpa only [ModelFilter.dot,one_mul,add_zero,← add_assoc,pop] using equation mem [(1,6)] (fun p => if p 2 = 1 ∧ axis 1 p = 2 then 1 else 0) (by decide +kernel)
    have g20 : w Y 2 = pop Y 1 2 0 := by
      simpa only [ModelFilter.dot,one_mul,add_zero,← add_assoc,pop] using equation mem [(1,2)] (fun p => if p 2 = 2 ∧ axis 1 p = 0 then 1 else 0) (by decide +kernel)
    unfold Ground Upper
    rw [← g00, ← g01, ← g02, ← g03, ← g04, ← g10, ← g11, ← g12, ← g20]
    exact ⟨m1.2 (by omega),by omega⟩
  · change Ground Y 2 ∧ Upper Y 2
    have g00 : w Y 8+w Y 14+w Y 18+w Y 20+w Y 21 = pop Y 2 0 0 := by
      simpa only [ModelFilter.dot,one_mul,add_zero,← add_assoc,pop] using equation mem [(1,8),(1,14),(1,18),(1,20),(1,21)] (fun p => if p 2 = 0 ∧ axis 2 p = 0 then 1 else 0) (by decide +kernel)
    have g01 : w Y 7+w Y 13+w Y 17+w Y 19 = pop Y 2 0 1 := by
      simpa only [ModelFilter.dot,one_mul,add_zero,← add_assoc,pop] using equation mem [(1,7),(1,13),(1,17),(1,19)] (fun p => if p 2 = 0 ∧ axis 2 p = 1 then 1 else 0) (by decide +kernel)
    have g02 : w Y 5+w Y 11+w Y 15 = pop Y 2 0 2 := by
      simpa only [ModelFilter.dot,one_mul,add_zero,← add_assoc,pop] using equation mem [(1,5),(1,11),(1,15)] (fun p => if p 2 = 0 ∧ axis 2 p = 2 then 1 else 0) (by decide +kernel)
    have g03 : w Y 3+w Y 9 = pop Y 2 0 3 := by
      simpa only [ModelFilter.dot,one_mul,add_zero,← add_assoc,pop] using equation mem [(1,3),(1,9)] (fun p => if p 2 = 0 ∧ axis 2 p = 3 then 1 else 0) (by decide +kernel)
    have g04 : w Y 0 = pop Y 2 0 4 := by
      simpa only [ModelFilter.dot,one_mul,add_zero,← add_assoc,pop] using equation mem [(1,0)] (fun p => if p 2 = 0 ∧ axis 2 p = 4 then 1 else 0) (by decide +kernel)
    have g10 : w Y 6+w Y 12+w Y 16 = pop Y 2 1 0 := by
      simpa only [ModelFilter.dot,one_mul,add_zero,← add_assoc,pop] using equation mem [(1,6),(1,12),(1,16)] (fun p => if p 2 = 1 ∧ axis 2 p = 0 then 1 else 0) (by decide +kernel)
    have g11 : w Y 4+w Y 10 = pop Y 2 1 1 := by
      simpa only [ModelFilter.dot,one_mul,add_zero,← add_assoc,pop] using equation mem [(1,4),(1,10)] (fun p => if p 2 = 1 ∧ axis 2 p = 1 then 1 else 0) (by decide +kernel)
    have g12 : w Y 1 = pop Y 2 1 2 := by
      simpa only [ModelFilter.dot,one_mul,add_zero,← add_assoc,pop] using equation mem [(1,1)] (fun p => if p 2 = 1 ∧ axis 2 p = 2 then 1 else 0) (by decide +kernel)
    have g20 : w Y 2 = pop Y 2 2 0 := by
      simpa only [ModelFilter.dot,one_mul,add_zero,← add_assoc,pop] using equation mem [(1,2)] (fun p => if p 2 = 2 ∧ axis 2 p = 0 then 1 else 0) (by decide +kernel)
    unfold Ground Upper
    rw [← g00, ← g01, ← g02, ← g03, ← g04, ← g10, ← g11, ← g12, ← g20]
    exact ⟨m2.2 (by omega),by omega⟩
assert_kernel_only profiles
end Zakharov.Family.LiftZ
