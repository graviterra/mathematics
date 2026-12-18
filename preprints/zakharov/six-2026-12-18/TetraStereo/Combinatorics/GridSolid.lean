import TetraStereo.Combinatorics.GridSet0
import TetraStereo.Combinatorics.GridSet1Z
import TetraStereo.Combinatorics.GridSet1M
import TetraStereo.Combinatorics.GridSet1P
import TetraStereo.Combinatorics.GridSet2ZZ
import TetraStereo.Combinatorics.GridSet2ZM
import TetraStereo.Combinatorics.GridSet2ZP
import TetraStereo.Combinatorics.GridSet2MZ
import TetraStereo.Combinatorics.GridSet2MM
import TetraStereo.Combinatorics.GridSet2MP
import TetraStereo.Combinatorics.GridSet2PZ
import TetraStereo.Combinatorics.GridSet2PM
import TetraStereo.Combinatorics.GridSet2PP
import TetraStereo.Combinatorics.GridSet3Z
import TetraStereo.Combinatorics.GridSet3M
import TetraStereo.Combinatorics.GridSet3P
import TetraStereo.Combinatorics.GridSet4ZZ
import TetraStereo.Combinatorics.GridSet4ZM
import TetraStereo.Combinatorics.GridSet4ZP
import TetraStereo.Combinatorics.GridSet4MZ
import TetraStereo.Combinatorics.GridSet4MM
import TetraStereo.Combinatorics.GridSet4MP
import TetraStereo.Combinatorics.GridSet4PZ
import TetraStereo.Combinatorics.GridSet4PM
import TetraStereo.Combinatorics.GridSet4PP
import TetraStereo.Combinatorics.GridExtra
import TetraStereo.Combinatorics.SpatDispatch

/-! All five layouts, with all 25 combinations of normalized walls. -/
namespace Zakharov.Slice.Spatial.Grid
open Family Finset
variable {m : ℕ} {b : Fin 3 → Row (Fin m)}
theorem normal0 : Normal (layouts[0]!).1 (layouts[0]!).2 := by
  intro m b hf ho inside base extras
  exact layout0 b hf ho inside (base.list empty)

theorem normal1 : Normal (layouts[1]!).1 (layouts[1]!).2 := by
  intro m b hf ho inside base extras
  obtain ⟨k0,e0⟩ := wall_at ho (extras (-1,0) (by decide +kernel))
  have h0 := extra ho base.1 base.2.1 e0 (by decide) (by decide)
  rcases (show k0 = -1 ∨ k0 = 0 ∨ k0 = 1 by omega) with rfl|rfl|rfl
  · exact layout1Z b hf ho inside (base.list (Wall.list (n:=233) e0 empty))
  · exact layout1M b hf ho inside (base.list (Wall.list (n:=234) e0 empty))
  · exact layout1P b hf ho inside (base.list (Wall.list (n:=235) e0 empty))

theorem normal2 : Normal (layouts[2]!).1 (layouts[2]!).2 := by
  intro m b hf ho inside base extras
  obtain ⟨k0,e0⟩ := wall_at ho (extras (-1,0) (by decide +kernel))
  have h0 := extra ho base.1 base.2.1 e0 (by decide) (by decide)
  obtain ⟨k1,e1⟩ := wall_at ho (extras (0,-1) (by decide +kernel))
  have h1 := extra ho base.1 base.2.2 e1 (by decide) (by decide)
  rcases (show k0 = -1 ∨ k0 = 0 ∨ k0 = 1 by omega) with rfl|rfl|rfl
  · rcases (show k1 = -1 ∨ k1 = 0 ∨ k1 = 1 by omega) with rfl|rfl|rfl
    · exact layout2ZZ b hf ho inside (base.list (Wall.list (n:=233) e0 (Wall.list (n:=323) e1 empty)))
    · exact layout2ZM b hf ho inside (base.list (Wall.list (n:=233) e0 (Wall.list (n:=324) e1 empty)))
    · exact layout2ZP b hf ho inside (base.list (Wall.list (n:=233) e0 (Wall.list (n:=325) e1 empty)))
  · rcases (show k1 = -1 ∨ k1 = 0 ∨ k1 = 1 by omega) with rfl|rfl|rfl
    · exact layout2MZ b hf ho inside (base.list (Wall.list (n:=234) e0 (Wall.list (n:=323) e1 empty)))
    · exact layout2MM b hf ho inside (base.list (Wall.list (n:=234) e0 (Wall.list (n:=324) e1 empty)))
    · exact layout2MP b hf ho inside (base.list (Wall.list (n:=234) e0 (Wall.list (n:=325) e1 empty)))
  · rcases (show k1 = -1 ∨ k1 = 0 ∨ k1 = 1 by omega) with rfl|rfl|rfl
    · exact layout2PZ b hf ho inside (base.list (Wall.list (n:=235) e0 (Wall.list (n:=323) e1 empty)))
    · exact layout2PM b hf ho inside (base.list (Wall.list (n:=235) e0 (Wall.list (n:=324) e1 empty)))
    · exact layout2PP b hf ho inside (base.list (Wall.list (n:=235) e0 (Wall.list (n:=325) e1 empty)))

theorem normal3 : Normal (layouts[3]!).1 (layouts[3]!).2 := by
  intro m b hf ho inside base extras
  obtain ⟨k0,e0⟩ := wall_at ho (extras (0,-1) (by decide +kernel))
  have h0 := extra ho base.1 base.2.2 e0 (by decide) (by decide)
  rcases (show k0 = -1 ∨ k0 = 0 ∨ k0 = 1 by omega) with rfl|rfl|rfl
  · exact layout3Z b hf ho inside (base.list (Wall.list (n:=323) e0 empty))
  · exact layout3M b hf ho inside (base.list (Wall.list (n:=324) e0 empty))
  · exact layout3P b hf ho inside (base.list (Wall.list (n:=325) e0 empty))

theorem normal4 : Normal (layouts[4]!).1 (layouts[4]!).2 := by
  intro m b hf ho inside base extras
  obtain ⟨k0,e0⟩ := wall_at ho (extras (0,-1) (by decide +kernel))
  have h0 := extra ho base.1 base.2.2 e0 (by decide) (by decide)
  obtain ⟨k1,e1⟩ := wall_at ho (extras (2,0) (by decide +kernel))
  have h1 := extra ho base.2.1 base.1 e1 (by decide) (by decide)
  rcases (show k0 = -1 ∨ k0 = 0 ∨ k0 = 1 by omega) with rfl|rfl|rfl
  · rcases (show k1 = -1 ∨ k1 = 0 ∨ k1 = 1 by omega) with rfl|rfl|rfl
    · exact layout4ZZ b hf ho inside (base.list (Wall.list (n:=323) e0 (Wall.list (n:=533) e1 empty)))
    · exact layout4ZM b hf ho inside (base.list (Wall.list (n:=323) e0 (Wall.list (n:=534) e1 empty)))
    · exact layout4ZP b hf ho inside (base.list (Wall.list (n:=323) e0 (Wall.list (n:=535) e1 empty)))
  · rcases (show k1 = -1 ∨ k1 = 0 ∨ k1 = 1 by omega) with rfl|rfl|rfl
    · exact layout4MZ b hf ho inside (base.list (Wall.list (n:=324) e0 (Wall.list (n:=533) e1 empty)))
    · exact layout4MM b hf ho inside (base.list (Wall.list (n:=324) e0 (Wall.list (n:=534) e1 empty)))
    · exact layout4MP b hf ho inside (base.list (Wall.list (n:=324) e0 (Wall.list (n:=535) e1 empty)))
  · rcases (show k1 = -1 ∨ k1 = 0 ∨ k1 = 1 by omega) with rfl|rfl|rfl
    · exact layout4PZ b hf ho inside (base.list (Wall.list (n:=325) e0 (Wall.list (n:=533) e1 empty)))
    · exact layout4PM b hf ho inside (base.list (Wall.list (n:=325) e0 (Wall.list (n:=534) e1 empty)))
    · exact layout4PP b hf ho inside (base.list (Wall.list (n:=325) e0 (Wall.list (n:=535) e1 empty)))


theorem chart_test : ChartTest := by
  intro m b hf ho _ s e mem inside A B C ext
  have norm : Normal s e := by
    simp only [layouts,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact normal0
    · exact normal1
    · exact normal2
    · exact normal3
    · exact normal4
  exact normalize norm hf ho inside A B C ext

theorem solid : SolidClassification := Spatial.classification chart_test

assert_kernel_only chart_test
assert_kernel_only solid
end Zakharov.Slice.Spatial.Grid
