import TetraStereo.Combinatorics.LiftZIncidence
namespace Zakharov.Family.LiftZ.Eight
open Ten Finset Face Columns
variable {n : ℕ} {Y : Configuration (Fin n) 3} {a b c d : I}

def root (Y : Configuration (Fin n) 3) (a : I) := 3*O Y a + V Y a
def pack (Y : Configuration (Fin n) 3) (a b c d : I) := X Y a d + 3*X Y b d + 9*X Y c d

theorem rdecode (h : CutRules Y) (a : I) :
    root Y a < 9 ∧ o (root Y a) = O Y a ∧ v (root Y a) = V Y a := by
  have ho : O Y a ≤ 2 := cap h _
  have hv : V Y a ≤ 2 := cap h _
  unfold root o v
  omega

theorem pdecode (h : CutRules Y) (a b c d : I) :
    pack Y a b c d < 27 ∧ A (pack Y a b c d) = X Y a d ∧
      B (pack Y a b c d) = X Y b d ∧ C (pack Y a b c d) = X Y c d := by
  have ha : X Y a d ≤ 2 := cap h _
  have hb : X Y b d ≤ 2 := cap h _
  have hc : X Y c d ≤ 2 := cap h _
  unfold pack A B C
  omega

theorem face_ok [Fact (n ≠ 9)] (h : CutRules Y) (mem : ∀ i, Y i ∈ model7) (hd : Distinct a b c d) :
    Columns.face (root Y a) (root Y b) (root Y c) (root Y d)
      (X Y a b) (X Y a c) (X Y b a) (X Y b c) (X Y c a) (X Y c b) := by
  have fa := bottomEq mem hd
  have ra := zeroEq mem hd
  have rb := zeroEq mem (show Distinct b a c d by unfold Distinct at *;grind)
  obtain ⟨le,eq⟩ := layers h mem d (Or.inl rfl)
  simp only [Columns.face,fun j => (rdecode h j).2.1,fun j => (rdecode h j).2.2,fa,
    Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
  refine ⟨le,or_iff_not_imp_left.mpr ?_⟩
  intro n
  have m0 := eq (not_not.mp n) a
  have m1 := eq (not_not.mp n) b
  omega

theorem col_ok [Fact (n ≠ 9)] (h : CutRules Y) (mem : ∀ i, Y i ∈ model7) (hd : Distinct a b c d) :
    Columns.col (root Y a) (root Y b) (root Y c) (pack Y a b c d) := by
  have ma := middle h mem (show Distinct b d c a by unfold Distinct at hd ⊢;grind)
  have mb := middle h mem (show Distinct a d c b by unfold Distinct at hd ⊢;grind)
  have mc := middle h mem (show Distinct a d b c by unfold Distinct at hd ⊢;grind)
  have fa := middleEq mem hd
  have ra := oneEq mem hd
  have rb := oneEq mem (show Distinct b a c d by unfold Distinct at hd ⊢;grind)
  have rc := oneEq mem (show Distinct c a b d by unfold Distinct at hd ⊢;grind)
  obtain ⟨le,eq⟩ := layers h mem d (Or.inr rfl)
  obtain ⟨_,u,v,w⟩ := pdecode h a b c d
  simp only [Columns.col,S,u,v,w,fun j => (rdecode h j).2.1,
    Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
  refine ⟨⟨⟨⟨ma,mb⟩,mc⟩,by omega⟩,?_⟩
  by_cases e : count Y d 1 = 9
  · have m0 := eq e a
    have m1 := eq e b
    have m2 := eq e c
    right
    omega
  · left
    omega

assert_kernel_only face_ok
assert_kernel_only col_ok
end Zakharov.Family.LiftZ.Eight
