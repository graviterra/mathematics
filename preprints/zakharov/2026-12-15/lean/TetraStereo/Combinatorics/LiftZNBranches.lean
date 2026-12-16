import TetraStereo.Combinatorics.LiftZNBlock00
import TetraStereo.Combinatorics.LiftZNBlock01
import TetraStereo.Combinatorics.LiftZNBlock02
import TetraStereo.Combinatorics.LiftZNBlock03
import TetraStereo.Combinatorics.LiftZNBlock04
import TetraStereo.Combinatorics.LiftZNBlock05
import TetraStereo.Combinatorics.LiftZNBlock06
import TetraStereo.Combinatorics.LiftZNBlock07
import TetraStereo.Combinatorics.LiftZNBlock08
import TetraStereo.Combinatorics.LiftZNBlock09
import TetraStereo.Combinatorics.LiftZNBlock10
import TetraStereo.Combinatorics.LiftZNBlock11
import TetraStereo.Combinatorics.LiftZNBlock12
import TetraStereo.Combinatorics.LiftZNBlock13

namespace Zakharov.Family.LiftZ.Nineteen

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
theorem branches {a b c d : ℕ} (h : a ≤ b) (i : b ≤ c) (j : c ≤ d) (t : d < 9) :
    branch19 a b c d := by
  let tail (a : ℕ) := (List.range 9).filter (fun b => a ≤ b)
  let expected := (List.range 9).flatMap fun a => (tail a).flatMap fun b =>
    (tail b).flatMap fun c => (tail c).map fun d => 729*a+81*b+9*c+d
  have cover : expected = partitions.flatten := by
    unfold expected tail
    decide +kernel
  have join {a b} (p : a ≤ b) (q : b < 9) : b ∈ tail a :=
    List.mem_filter.mpr ⟨List.mem_range.mpr q,decide_eq_true p⟩
  have incl : 729*a+81*b+9*c+d ∈ partitions.flatten := by
    rw [← cover]
    exact List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (by omega),
      List.mem_flatMap.mpr ⟨b,join h (by omega),List.mem_flatMap.mpr ⟨c,join i (by omega),
        List.mem_map.mpr ⟨d,join j t,rfl⟩⟩⟩⟩
  have ok : partitions.flatten.all verify = true := by
    simp only [partitions,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,
      checked0,checked1,checked2,checked3,checked4,checked5,
      checked6,checked7,checked8,checked9,checked10,checked11,
      checked12,checked13,checked14,checked15,checked16,checked17,
      checked18,checked19,checked20,checked21,checked22,checked23,
      checked24,checked25,checked26,checked27,checked28,checked29,
      checked30,checked31,checked32,checked33,checked34,checked35,
      checked36,checked37,checked38,checked39,checked40,checked41,
      checked42,checked43,checked44,checked45,checked46,checked47,
      checked48,checked49,checked50,checked51,checked52,Bool.and_true]
  have bv := List.all_eq_true.mp ok _ incl
  change verify (729*a+81*b+9*c+d) = true at bv
  unfold verify at bv
  rw [show (729*a+81*b+9*c+d)/729 = a by omega,
      show (729*a+81*b+9*c+d)/81%9 = b by omega,
      show (729*a+81*b+9*c+d)/9%9 = c by omega,
      show (729*a+81*b+9*c+d)%9 = d by omega] at bv
  exact bv

assert_kernel_only branches

end Zakharov.Family.LiftZ.Nineteen
