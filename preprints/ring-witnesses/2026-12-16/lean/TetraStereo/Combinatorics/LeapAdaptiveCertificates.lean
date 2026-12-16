import TetraStereo.Combinatorics.LeapAdaptiveTree

/-! # Two finite decision trees on the 210-site backbone

The subtrees use zero for agreement with the reported reference at site
zero. The verifier quantifies over the original blocks, without assuming
the reference answer was correct.
-/
namespace TetraStereo.Combinatorics.Universal.Recover.Adaptive
open Tree

def reverseAnswers : Tree → Tree
  | leaf p => leaf p
  | ask i a b => ask i (reverseAnswers b) (reverseAnswers a)

def reference (t : Tree) : Tree := ask 0 t (reverseAnswers t)

def clean : Tree := reference <|
  ask 7 (ask 14 (ask 21 (ask 28 (leaf 7) (leaf 5)) (leaf 5)) (ask 5 (leaf 5) (leaf 3)))
    (ask 15 (ask 10 (leaf 5) (leaf 3)) (leaf 2))

def tolerant : Tree := reference <|
  ask 1 (ask 2 (ask 3 (ask 4 (ask 5 (ask 6 (ask 7 (ask 8 (ask 14 (leaf 7) (leaf 5)) (ask 13 (leaf 7) (leaf 5))) (ask 12 (leaf 7) (leaf 5)))
              (ask 13 (ask 11 (leaf 7) (leaf 5)) (leaf 7)))
            (ask 12 (ask 35 (leaf 7) (ask 8 (leaf 5) (leaf 3))) (leaf 7)))
          (ask 49 (ask 14 (leaf 7) (ask 9 (leaf 7) (leaf 5)))
            (ask 64 (ask 9 (leaf 7) (leaf 5)) (ask 9 (ask 7 (leaf 5) (leaf 3)) (leaf 5)))))
        (ask 63 (ask 10 (ask 8 (ask 9 (leaf 7) (leaf 5)) (leaf 5)) (leaf 7))
          (ask 93 (ask 8 (leaf 7) (leaf 5)) (ask 8 (ask 15 (leaf 5) (ask 5 (leaf 3) (leaf 2))) (leaf 5)))))
      (ask 51 (ask 92 (ask 8 (ask 7 (ask 14 (leaf 7) (leaf 5)) (leaf 5)) (ask 3 (leaf 3) (leaf 5)))
          (ask 26 (ask 7 (ask 5 (leaf 5) (leaf 3)) (leaf 5))
            (ask 20 (ask 5 (leaf 5) (leaf 3)) (ask 5 (ask 4 (leaf 3) (leaf 2)) (leaf 3)))))
        (ask 100 (ask 77 (leaf 7) (ask 5 (leaf 5) (leaf 3))) (leaf 7))))
    (ask 91 (ask 120 (ask 3 (ask 6 (ask 7 (ask 14 (leaf 7) (ask 2 (leaf 5) (leaf 3))) (ask 10 (leaf 5) (leaf 3)))
            (ask 13 (leaf 5) (leaf 7)))
          (ask 10 (ask 5 (leaf 5) (leaf 2)) (leaf 7)))
        (leaf 7))
      (ask 120 (ask 6 (ask 25 (ask 36 (ask 3 (leaf 3) (leaf 2)) (leaf 5))
            (ask 3 (ask 4 (ask 9 (leaf 3) (leaf 2)) (leaf 3)) (ask 4 (leaf 2) (ask 9 (leaf 3) (leaf 2)))))
          (ask 25 (leaf 5) (ask 36 (ask 3 (leaf 3) (leaf 2)) (leaf 5))))
        (ask 4 (ask 11 (leaf 7) (ask 6 (leaf 2) (leaf 5)))
          (ask 7 (ask 14 (leaf 7) (leaf 5))
            (ask 8 (ask 2 (leaf 3) (leaf 5)) (ask 15 (ask 3 (leaf 3) (leaf 5)) (leaf 7)))))))

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

theorem clean_size : depth clean = 5 ∧ legal 210 [] clean = true := by decide +kernel
theorem tolerant_size : depth tolerant = 10 ∧ legal 210 [] tolerant = true := by decide +kernel

theorem clean_2 : check clean 0 2 = true := by decide +kernel

theorem clean_3 : check clean 0 3 = true := by decide +kernel

theorem clean_5 : check clean 0 5 = true := by decide +kernel

theorem clean_7 : check clean 0 7 = true := by decide +kernel

theorem clean_solves : solves clean 0 := by
  apply sound
  intro p hp
  simp at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact clean_2
  · exact clean_3
  · exact clean_5
  · exact clean_7

assert_kernel_only clean_size
assert_kernel_only clean_solves

theorem tolerant_2 : check tolerant 1 2 = true := by decide +kernel

theorem tolerant_3 : check tolerant 1 3 = true := by decide +kernel

theorem tolerant_5 : check tolerant 1 5 = true := by decide +kernel

theorem tolerant_7 : check tolerant 1 7 = true := by decide +kernel

theorem tolerant_solves : solves tolerant 1 := by
  apply sound
  intro p hp
  simp at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact tolerant_2
  · exact tolerant_3
  · exact tolerant_5
  · exact tolerant_7

assert_kernel_only tolerant_size
assert_kernel_only tolerant_solves

end TetraStereo.Combinatorics.Universal.Recover.Adaptive
