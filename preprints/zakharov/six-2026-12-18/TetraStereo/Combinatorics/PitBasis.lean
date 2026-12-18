import TetraStereo.Combinatorics.PitTrial

/-!
# An affine frame with virtual midpoints

In the upper triangle every missing midpoint has occupied endpoints
and both other midpoints are present. Complete its value by translating
the parallel unit segment, which gives an integer. The endpoint average
then gives the range bound. This supplies one frame on every support.
-/
namespace Zakharov.Family.Pit
open Ten ModelFilter LiftZ

variable {Y : Data}

private def found (Y : Data) (p : Point) : Prop := ∃ i, Y i = p

private def mid (Y : Data) (p a b c d : Point) : Prop :=
  found Y p ∨ found Y a ∧ found Y b ∧ found Y c ∧ found Y d

private theorem occupied {k : ℕ} (pos : 0 < counts model9 Y k) :
    found Y (model9[k]?.getD 0) := by
  unfold found
  by_contra! bad
  simp [counts,ind,bad] at pos

set_option maxHeartbeats 2000000 in
private theorem frame (mem : ∀ i, Y i ∈ model9) (h : CutRules Y) :
    mid Y ![1,0,1] ![0,0,1] ![2,0,1] ![1,1,1] ![0,1,1] ∧
    mid Y ![0,1,1] ![0,0,1] ![0,2,1] ![1,1,1] ![1,0,1] ∧
    mid Y ![1,1,1] ![0,2,1] ![2,0,1] ![1,0,1] ![0,1,1] ∧
    found Y ![0,0,2] := by
  obtain ⟨tot,bot,top,tip,e0,e1,e2,p4,p10,p12,_⟩ := levels mem h
  have apex : 0 < counts model9 Y 2 := by clear * - tot bot top; omega
  have eight : 8 ≤ counts model9 Y 1 + counts model9 Y 4 + counts model9 Y 6 +
      counts model9 Y 10 + counts model9 Y 12 + counts model9 Y 16 := by
    clear * - tot bot tip; omega
  have c1 := capacity mem h ⟨0,1,1,![0,0,1],![![],![],![]],[![]]⟩
    2 [(1,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c6 := capacity mem h ⟨0,1,1,![0,2,1],![![],![],![]],[![]]⟩
    2 [(1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c16 := capacity mem h ⟨0,1,1,![2,0,1],![![],![],![]],[![]]⟩
    2 [(1,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [dot,one_mul,add_zero] at c1 c6 c16
  clear tot bot top tip
  refine ⟨?_,?_,?_,occupied apex⟩
  · by_cases pos : 0 < counts model9 Y 10
    · exact .inl (occupied pos)
    exact .inr ⟨occupied (k:=1) (by omega),occupied (k:=16) (by omega),
      occupied (k:=12) (by omega),occupied (k:=4) (by omega)⟩
  · by_cases pos : 0 < counts model9 Y 4
    · exact .inl (occupied pos)
    exact .inr ⟨occupied (k:=1) (by omega),occupied (k:=6) (by omega),
      occupied (k:=12) (by omega),occupied (k:=10) (by omega)⟩
  · by_cases pos : 0 < counts model9 Y 12
    · exact .inl (occupied pos)
    exact .inr ⟨occupied (k:=6) (by omega),occupied (k:=16) (by omega),
      occupied (k:=10) (by omega),occupied (k:=4) (by omega)⟩

private def scaled (m n : ℤ) := ∃ t : ℤ, (0 ≤ t ∧ t ≤ 3) ∧ m*t = n

private theorem virtual {f : Point → ℤ} {m : ℤ} (hm : m ≠ 0)
    (onSite : ∀ p, found Y p → scaled m (f p)) {p a b c d : Point} (cover : mid Y p a b c d)
    (avg : 2*f p = f a + f b) (byShift : f p = f a + f c - f d) : scaled m (f p) := by
  rcases cover with direct|⟨ha,hb,hc,hd⟩
  · exact onSite _ direct
  obtain ⟨u,ru,eu⟩ := onSite _ ha
  obtain ⟨v,rv,ev⟩ := onSite _ hb
  obtain ⟨w,_,ew⟩ := onSite _ hc
  obtain ⟨z,_,ez⟩ := onSite _ hd
  have et : m*(u+w-z) = f p := by rw [mul_sub,mul_add,eu,ew,ez,byShift]
  have bound : 2*(u+w-z) = u+v := by
    apply mul_left_cancel₀ hm
    rw [mul_left_comm,et,mul_add,eu,ev,avg]
  exact ⟨u+w-z,by omega,et⟩

set_option maxHeartbeats 1200000 in
theorem basis (mem : ∀ i, Y i ∈ model9) (h : CutRules Y) (r : Row (Fin 19))
    (gen : Generated Y (fun _ => True) r) (rg : ∀ i, 0 ≤ r i ∧ r i ≤ 3) :
    ∃ q : Q, (0 ≤ q.1 ∧ q.1 ≤ 3) ∧ (0 ≤ q.2.1 ∧ q.2.1 ≤ 3) ∧
      (0 ≤ q.2.2.1 ∧ q.2.2.1 ≤ 3) ∧ (0 ≤ q.2.2.2 ∧ q.2.2.2 ≤ 3) ∧
      ∀ i, r i = eval (shift q) (Y i) := by
  obtain ⟨a,b,c,d⟩ := frame mem h
  obtain ⟨m,o,hm,g,hg⟩ := gen
  let f (p : Point) := o + ∑ j, g j*p j
  have site (p : Point) (hp : found Y p) : scaled m (f p) := by
    obtain ⟨i,rfl⟩ := hp
    exact ⟨r i,rg i,hg i trivial⟩
  obtain ⟨u,ru,eu⟩ := virtual hm site a (by simp [f,Fin.sum_univ_three];ring)
    (by simp [f,Fin.sum_univ_three];ring)
  obtain ⟨v,rv,ev⟩ := virtual hm site b (by simp [f,Fin.sum_univ_three];ring)
    (by simp [f,Fin.sum_univ_three];ring)
  obtain ⟨w,rw',ew⟩ := virtual hm site c (by simp [f,Fin.sum_univ_three];ring)
    (by simp [f,Fin.sum_univ_three];ring)
  obtain ⟨z,rz,ez⟩ := site _ d
  refine ⟨(u,v,w,z),ru,rv,rw',rz,fun i => ?_⟩
  apply mul_left_cancel₀ hm
  simp [f,Fin.sum_univ_three] at eu ev ew ez
  rw [hg i trivial,Fin.sum_univ_three]
  simp only [eval,shift]
  linear_combination -(1 - Y i 1 - (Y i 2 - 1))*eu -
    (1 - Y i 0 - (Y i 2 - 1))*ev - (Y i 0 + Y i 1 + Y i 2 - 2)*ew - (Y i 2-1)*ez

private theorem threeAt {f : Point → ℤ} (onSite : ∀ p, found Y p → f p = 3)
    {p a b c d : Point} (cover : mid Y p a b c d)
    (avg : 2*f p = f a + f b) : f p = 3 := by
  rcases cover with direct|⟨ha,hb,_,_⟩
  · exact onSite _ direct
  rw [onSite _ ha,onSite _ hb] at avg
  omega

theorem adds_of (mem : ∀ i, Y i ∈ model9) (h : CutRules Y) {r s t : Q}
    (sum : ∀ i, eval (shift r) (Y i) + eval (shift s) (Y i) + eval (shift t) (Y i) = 3) :
    adds r s t := by
  obtain ⟨a,b,c,d⟩ := frame mem h
  let f (p : Point) := eval (shift r) p + eval (shift s) p + eval (shift t) p
  have onSite (p : Point) (hp : found Y p) : f p = 3 := by
    obtain ⟨i,rfl⟩ := hp
    exact sum i
  have x := threeAt onSite a (by simp [f,eval];ring)
  have y := threeAt onSite b (by simp [f,eval];ring)
  have z := threeAt onSite c (by simp [f,eval];ring)
  have w := onSite _ d
  simp [f,eval,shift] at x y z w
  simp only [adds,Bool.and_eq_true,beq_iff_eq]
  omega

assert_kernel_only basis
assert_kernel_only adds_of
end Zakharov.Family.Pit
