import TetraStereo.Combinatorics.GeoHalfBox

namespace Zakharov.Slice.Half
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
theorem frame004 (d a b : ℤ) (h : admits 0 0 d 4 a b) :
    Handled 0 0 d 4 a b := by
  have key : (d = 0 ∧ a = -1 ∧ b = 0) ∨
      (d = 0 ∧ a = 0 ∧ b = 0) ∨
      (d = 1 ∧ a = 0 ∧ b = 0) ∨
      (d = 2 ∧ a = 0 ∧ b = 0) := by
    norm_num [admits] at h
    omega
  rcases key with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact ⟨(.cut (-4,0) (.cut (-3,1) (.cut (-3,0) (.cut (-4,4) (.thin (-1) 0 0) (.fit ⟨![![-1,0,0],![0,-1,0],![0,0,1]],![0,2,0],![![-1,0,0],![0,-1,0],![0,0,1]]⟩ .triangle)) (.thin (-1) 0 0)) (.thin (-1) 0 0)) (.fit ⟨![![-1,0,0],![0,1,0],![0,0,1]],![0,0,0],![![-1,0,0],![0,1,0],![0,0,1]]⟩ .triangle)),by decide +kernel⟩
  · exact ⟨(.cut (3,1) (.cut (4,0) (.cut (3,0) (.cut (2,0) (.cut (2,1) (.cut (1,0) (.fit ⟨![![0,-1,0],![1,0,0],![0,0,1]],![2,0,0],![![0,1,0],![-1,0,0],![0,0,1]]⟩ .triangle) (.thin (-1) 0 (-3))) (.thin (-1) 0 (-2))) (.thin (-1) 0 (-2))) (.thin (-1) 0 (-3))) (.fit ⟨![![0,1,0],![1,0,0],![0,0,1]],![0,0,0],![![0,1,0],![1,0,0],![0,0,1]]⟩ .triangle)) (.fit ⟨![![0,1,0],![1,0,0],![0,0,1]],![0,0,0],![![0,1,0],![1,0,0],![0,0,1]]⟩ .triangle)),by decide +kernel⟩
  · exact ⟨(.cut (3,0) (.cut (2,0) (.cut (2,1) (.cut (-1,0) (.cut (1,0) (.fit ⟨![![0,-1,0],![1,0,0],![0,0,1]],![2,0,0],![![0,1,0],![-1,0,0],![0,0,1]]⟩ .triangle) (.thin (-1) 0 (-3))) (.cut (1,0) (.thin (-1) 1 0) (.fit ⟨![![-1,0,0],![-1,1,0],![0,0,1]],![1,0,0],![![-1,0,0],![-1,1,0],![0,0,1]]⟩ (.compact 0 (by decide))))) (.thin (-1) 0 (-2))) (.thin (-1) 0 (-2))) (.cut (-1,0) (.thin (-1) 0 (-3)) (.fit ⟨![![-1,0,0],![0,1,0],![0,0,1]],![1,0,0],![![-1,0,0],![0,1,0],![0,0,1]]⟩ (.compact 2 (by decide))))),by decide +kernel⟩
  · exact ⟨(.cut (-2,0) (.cut (-1,1) (.cut (2,0) (.cut (2,1) (.cut (-1,0) (.cut (1,0) (.fit ⟨![![0,-1,0],![1,0,0],![0,0,1]],![2,0,0],![![0,1,0],![-1,0,0],![0,0,1]]⟩ .triangle) (.thin (-1) 0 (-3))) (.cut (1,0) (.thin (-1) 1 0) (.fit ⟨![![-1,0,0],![-1,1,0],![0,0,1]],![1,0,0],![![-1,0,0],![-1,1,0],![0,0,1]]⟩ (.compact 0 (by decide))))) (.thin (-1) 0 (-2))) (.thin (-1) 0 (-2))) (.cut (2,0) (.thin (-1) 1 (-1)) (.thin (-1) 0 (-2)))) (.cut (2,0) (.thin (-1) 1 (-1)) (.fit ⟨![![-1,0,0],![0,1,0],![0,0,1]],![1,0,0],![![-1,0,0],![0,1,0],![0,0,1]]⟩ .triangle))),by decide +kernel⟩

end Zakharov.Slice.Half
