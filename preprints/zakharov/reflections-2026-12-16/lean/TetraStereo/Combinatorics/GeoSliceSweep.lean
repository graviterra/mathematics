import TetraStereo.Combinatorics.GeoSliceBatch0
import TetraStereo.Combinatorics.GeoSliceBatch4
import TetraStereo.Combinatorics.GeoSliceBatch8
import TetraStereo.Combinatorics.GeoSliceBatch12
import TetraStereo.Combinatorics.GeoSliceBatch16
import TetraStereo.Combinatorics.GeoSliceBatch20
import TetraStereo.Combinatorics.GeoSliceBatch24
import TetraStereo.Combinatorics.GeoSliceBatch28
import TetraStereo.Combinatorics.GeoSliceBatch32
import TetraStereo.Combinatorics.GeoSliceBatch36
import TetraStereo.Combinatorics.GeoSliceBatch40
import TetraStereo.Combinatorics.GeoSliceBatch44
import TetraStereo.Combinatorics.GeoSliceBatch48
import TetraStereo.Combinatorics.GeoSliceBatch52
import TetraStereo.Combinatorics.GeoSliceBatch56
import TetraStereo.Combinatorics.GeoSliceBatch60
import TetraStereo.Combinatorics.GeoSliceBatch64
import TetraStereo.Combinatorics.GeoSliceBatch68
import TetraStereo.Combinatorics.GeoSliceBatch72
import TetraStereo.Combinatorics.GeoSliceBatch76

namespace Zakharov.Slice
set_option maxHeartbeats 1000000
theorem swept {t e k l : ℤ} (h : params t e k l) : Handled t e k l := by
  have ht : t = 0 ∨ t = 1 ∨ t = 2 := by unfold params at h; split at h <;> omega
  rcases ht with rfl | rfl | rfl
  · simp [params] at h
    obtain ⟨he,he',hk,hk',hl,hl'⟩ := h
    interval_cases e <;> interval_cases k <;> interval_cases l
    · exact case_0_0_0_0
    · exact case_0_0_0_1
    · exact case_0_0_0_2
    · exact case_0_0_0_3
    · exact case_0_0_0_4
    · exact case_0_0_1_0
    · exact case_0_0_1_1
    · exact case_0_0_1_2
    · exact case_0_0_1_3
    · exact case_0_0_1_4
    · exact case_0_0_2_0
    · exact case_0_0_2_1
    · exact case_0_0_2_2
    · exact case_0_0_2_3
    · exact case_0_0_2_4
    · exact case_0_0_3_0
    · exact case_0_0_3_1
    · exact case_0_0_3_2
    · exact case_0_0_3_3
    · exact case_0_0_3_4
    · exact case_0_0_4_0
    · exact case_0_0_4_1
    · exact case_0_0_4_2
    · exact case_0_0_4_3
    · exact case_0_0_4_4
    · exact case_0_1_0_0
    · exact case_0_1_0_1
    · exact case_0_1_0_2
    · exact case_0_1_0_3
    · exact case_0_1_0_4
    · exact case_0_1_1_0
    · exact case_0_1_1_1
    · exact case_0_1_1_2
    · exact case_0_1_1_3
    · exact case_0_1_1_4
    · exact case_0_1_2_0
    · exact case_0_1_2_1
    · exact case_0_1_2_2
    · exact case_0_1_2_3
    · exact case_0_1_2_4
    · exact case_0_1_3_0
    · exact case_0_1_3_1
    · exact case_0_1_3_2
    · exact case_0_1_3_3
    · exact case_0_1_3_4
    · exact case_0_1_4_0
    · exact case_0_1_4_1
    · exact case_0_1_4_2
    · exact case_0_1_4_3
    · exact case_0_1_4_4
  · simp [params] at h
    have he : 0 ≤ e ∧ e ≤ 0 := by omega
    have hk : 0 ≤ k ∧ k ≤ 7 := by omega
    obtain ⟨he0,he1⟩ := he
    obtain ⟨hk0,hk1⟩ := hk
    obtain rfl : l = 0 := by omega
    interval_cases e; interval_cases k
    · exact case_1_0_0_0
    · exact case_1_0_1_0
    · exact case_1_0_2_0
    · exact case_1_0_3_0
    · exact case_1_0_4_0
    · exact case_1_0_5_0
    · exact case_1_0_6_0
    · exact case_1_0_7_0
  · simp [params] at h
    have he : 0 ≤ e ∧ e ≤ 1 := by omega
    have hk : 0 ≤ k ∧ k ≤ 9 := by omega
    obtain ⟨he0,he1⟩ := he
    obtain ⟨hk0,hk1⟩ := hk
    obtain rfl : l = 0 := by omega
    interval_cases e <;> interval_cases k
    · exact case_2_0_0_0
    · exact case_2_0_1_0
    · exact case_2_0_2_0
    · exact case_2_0_3_0
    · exact case_2_0_4_0
    · exact case_2_0_5_0
    · exact case_2_0_6_0
    · exact case_2_0_7_0
    · exact case_2_0_8_0
    · exact case_2_0_9_0
    · exact case_2_1_0_0
    · exact case_2_1_1_0
    · exact case_2_1_2_0
    · exact case_2_1_3_0
    · exact case_2_1_4_0
    · exact case_2_1_5_0
    · exact case_2_1_6_0
    · exact case_2_1_7_0
    · exact case_2_1_8_0
    · exact case_2_1_9_0

assert_kernel_only swept
end Zakharov.Slice
