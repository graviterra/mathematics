import TetraStereo.Combinatorics.GeoHalfGrid003
import TetraStereo.Combinatorics.GeoHalfGrid004
import TetraStereo.Combinatorics.GeoHalfGrid012
import TetraStereo.Combinatorics.GeoHalfGrid013
import TetraStereo.Combinatorics.GeoHalfGrid014
import TetraStereo.Combinatorics.GeoHalfGrid103
import TetraStereo.Combinatorics.GeoHalfGrid104
import TetraStereo.Combinatorics.GeoHalfGrid112
import TetraStereo.Combinatorics.GeoHalfGrid113
import TetraStereo.Combinatorics.GeoHalfGrid114

namespace Zakharov.Slice.Half
theorem narrow_cases (p q d w a b : ℤ) (h : admits p q d w a b) : Handled p q d w a b := by
  have key : (p = 0 ∧ q = 0 ∧ w = 3) ∨
      (p = 0 ∧ q = 0 ∧ w = 4) ∨
      (p = 0 ∧ q = 1 ∧ w = 2) ∨
      (p = 0 ∧ q = 1 ∧ w = 3) ∨
      (p = 0 ∧ q = 1 ∧ w = 4) ∨
      (p = 1 ∧ q = 0 ∧ w = 3) ∨
      (p = 1 ∧ q = 0 ∧ w = 4) ∨
      (p = 1 ∧ q = 1 ∧ w = 2) ∨
      (p = 1 ∧ q = 1 ∧ w = 3) ∨
      (p = 1 ∧ q = 1 ∧ w = 4) := by
    unfold admits at h
    omega
  rcases key with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact frame003 d a b h
  · exact frame004 d a b h
  · exact frame012 d a b h
  · exact frame013 d a b h
  · exact frame014 d a b h
  · exact frame103 d a b h
  · exact frame104 d a b h
  · exact frame112 d a b h
  · exact frame113 d a b h
  · exact frame114 d a b h

assert_kernel_only narrow_cases
end Zakharov.Slice.Half
