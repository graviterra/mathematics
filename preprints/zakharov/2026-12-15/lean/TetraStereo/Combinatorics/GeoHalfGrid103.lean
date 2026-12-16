import TetraStereo.Combinatorics.GeoHalfBox

namespace Zakharov.Slice.Half
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
theorem frame103 (d a b : ℤ) (h : admits 1 0 d 3 a b) :
    Handled 1 0 d 3 a b := by
  have key : (d = 0 ∧ a = 0 ∧ b = 0) ∨
      (d = 1 ∧ a = 0 ∧ b = 0) := by
    norm_num [admits] at h
    omega
  rcases key with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact ⟨(.cut (0,3) (.cut (2,3) (.fit ⟨![![-1,0,0],![0,1,0],![0,0,1]],![1,0,0],![![-1,0,0],![0,1,0],![0,0,1]]⟩ (.compact 1 (by decide))) (.fit ⟨![![-1,0,0],![0,1,0],![0,0,1]],![1,0,0],![![-1,0,0],![0,1,0],![0,0,1]]⟩ .triangle)) (.cut (2,3) (.fit ⟨![![0,1,0],![1,0,0],![0,0,1]],![0,0,0],![![0,1,0],![1,0,0],![0,0,1]]⟩ .triangle) (.thin (-1) 0 (-2)))),by decide +kernel⟩
  · exact ⟨(.cut (0,3) (.cut (1,3) (.fit ⟨![![-1,1,0],![0,1,0],![0,0,1]],![0,0,0],![![-1,1,0],![0,1,0],![0,0,1]]⟩ (.compact 1 (by decide))) (.fit ⟨![![-1,0,0],![0,1,0],![0,0,1]],![1,0,0],![![-1,0,0],![0,1,0],![0,0,1]]⟩ .triangle)) (.thin (-1) 0 (-2))),by decide +kernel⟩

end Zakharov.Slice.Half
