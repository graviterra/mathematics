import TetraStereo.Combinatorics.LiftZPack
import Mathlib.Data.Fin.Tuple.Sort

namespace Zakharov.Family.LiftZ.Eight
open Ten Finset Face Columns
variable {Y : Array} {a b c d : I}

theorem order {n : ℕ} (Y : Configuration (Fin n) 3) : ∃ a b c d : I, Distinct a b c d ∧
    root Y a ≤ root Y b ∧ root Y b ≤ root Y c ∧ root Y c ≤ root Y d := by
  let f := Tuple.sort (root Y)
  have mono : Monotone (root Y ∘ f) := Tuple.monotone_sort _
  exact ⟨f 0,f 1,f 2,f 3,by simp [Distinct],mono (show (0:I)≤1 by decide),
    mono (show (1:I)≤2 by decide), mono (show (2:I)≤3 by decide)⟩

def recognized (Y : Array) (a b c d : I) :=
  forms (root Y a) (root Y b) (root Y c) (root Y d)
    (pack Y b c d a) (pack Y a c d b) (pack Y a b d c) (pack Y a b c d)

set_option maxHeartbeats 2500000 in
theorem sorted (h : CutRules Y) (mem : ∀ i, Y i ∈ model7) :
    ∃ a b c d, Distinct a b c d ∧ recognized Y a b c d := by
  letI : Fact ((20:ℕ) ≠ 9) := ⟨by decide⟩
  obtain ⟨a,b,c,d,hd,s,t,u⟩ := order Y
  have ea : Distinct b c d a := by unfold Distinct at hd ⊢; grind
  have eb : Distinct a c d b := by unfold Distinct at hd ⊢; grind
  have ec : Distinct a b d c := by unfold Distinct at hd ⊢; grind
  refine ⟨a,b,c,d,hd,four s t u (rdecode h d).1 (pdecode h b c d a).1 (pdecode h a c d b).1
    (pdecode h a b d c).1 (pdecode h a b c d).1 (col_ok h mem ea) (col_ok h mem eb)
    (col_ok h mem ec) (col_ok h mem hd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  all_goals
    simp only [roots,S,m,Columns.edge,decide_eq_true_eq,fun j => (rdecode h j).2.1,
      fun j => (rdecode h j).2.2,fun i j k l => (pdecode h i j k l).2.1,
      fun i j k l => (pdecode h i j k l).2.2.1,fun i j k l => (pdecode h i j k l).2.2.2]
  · have := totalEq mem hd
    omega
  · have la := (layers h mem a (Or.inl rfl)).1
    have lb := (layers h mem b (Or.inl rfl)).1
    have lc := (layers h mem c (Or.inl rfl)).1
    have ld := (layers h mem d (Or.inl rfl)).1
    rw [← bottomEq mem ea] at la
    rw [← bottomEq mem eb] at lb
    rw [← bottomEq mem ec] at lc
    rw [← bottomEq mem hd] at ld
    have := totalEq mem hd
    omega
  · exact edge h mem hd
  · exact edge h mem eb
  · exact edge h mem ea
  · exact edge (a:=a) (b:=d) (c:=b) (d:=c) h mem (by unfold Distinct at hd ⊢;grind)
  · exact edge (a:=b) (b:=d) (c:=a) (d:=c) h mem (by unfold Distinct at hd ⊢;grind)
  · exact edge (a:=c) (b:=d) (c:=a) (d:=b) h mem (by unfold Distinct at hd ⊢;grind)
  · exact face_ok h mem hd
  · exact face_ok h mem ec
  · exact face_ok h mem eb
  · exact face_ok h mem ea

assert_kernel_only sorted
end Zakharov.Family.LiftZ.Eight
