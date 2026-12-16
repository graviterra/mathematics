import TetraStereo.Combinatorics.GeoHalfBox

namespace Zakharov.Slice.Half
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
theorem frame014 (d a b : ℤ) (h : admits 0 1 d 4 a b) :
    Handled 0 1 d 4 a b := by
  have key : (d = 0 ∧ a = -1 ∧ b = -1) ∨
      (d = 0 ∧ a = -1 ∧ b = 0) ∨
      (d = 0 ∧ a = 0 ∧ b = -1) ∨
      (d = 0 ∧ a = 0 ∧ b = 0) ∨
      (d = 1 ∧ a = 0 ∧ b = 0) ∨
      (d = 2 ∧ a = 0 ∧ b = 0) := by
    norm_num [admits] at h
    omega
  rcases key with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact ⟨(.cut (-4,3) (.thin (-1) 0 0) (.fit ⟨![![0,-1,0],![-1,0,0],![0,0,1]],![2,0,0],![![0,-1,0],![-1,0,0],![0,0,1]]⟩ (.compact 2 (by decide)))),by decide +kernel⟩
  · exact ⟨(.thin (-1) 0 0),by decide +kernel⟩
  · exact ⟨(.thin (-1) 0 0),by decide +kernel⟩
  · exact ⟨(.cut (4,3) (.thin (-1) 0 (-3)) (.fit ⟨![![0,-1,0],![1,0,0],![0,0,1]],![2,0,0],![![0,1,0],![-1,0,0],![0,0,1]]⟩ (.compact 2 (by decide)))),by decide +kernel⟩
  · exact ⟨(.thin (-1) 0 (-3)),by decide +kernel⟩
  · exact ⟨(.thin (-1) 0 (-2)),by decide +kernel⟩

end Zakharov.Slice.Half
