import TetraStereo.Combinatorics.LeapAdaptiveTree

/-! # Decision certificate for 3 errors on 210 registered sites

Each ask node gives the site and subtrees for false and true. The kernel
checks every mixed prime block and all allowed response histories.
-/
namespace TetraStereo.Combinatorics.Universal.Recover.Adaptive
open Tree

set_option maxHeartbeats 12000000
set_option maxRecDepth 8000

private def part3_0 : Tree :=
  (ask 79 (leaf 7) (leaf 5))

private def part3_1 : Tree :=
  (ask 50 (leaf 7) (leaf 5))

private def part3_2 : Tree :=
  (ask 13 (ask 25 (ask 37 (ask 44 (leaf 7) part3_0) (ask 42 (leaf 7) (leaf 5))) (ask 30 (leaf 7) (ask 15 (leaf 7) part3_1))) (ask 23 (leaf 7) (ask 33 (leaf 7) (ask 18 (leaf 7) (leaf 5)))))

private def part3_3 : Tree :=
  (ask 56 (leaf 7) (ask 51 (leaf 7) (ask 26 (leaf 7) (ask 11 (leaf 7) (leaf 5)))))

private def part3_4 : Tree :=
  (ask 84 (leaf 7) (ask 44 (leaf 7) (ask 19 (leaf 7) (ask 54 (leaf 7) (leaf 5)))))

private def part3_5 : Tree :=
  (ask 44 (ask 79 (leaf 7) (ask 19 (leaf 7) (ask 54 (leaf 7) (leaf 5)))) (ask 19 (ask 24 (leaf 7) (ask 59 (leaf 7) (leaf 5))) (ask 54 (ask 24 (leaf 7) (leaf 5)) (leaf 5))))

private def part3_6 : Tree :=
  (ask 30 (leaf 7) (ask 65 (leaf 7) (ask 100 (leaf 7) (leaf 5))))

private def part3_7 : Tree :=
  (ask 29 (leaf 7) (ask 54 (leaf 7) (leaf 5)))

private def part3_8 : Tree :=
  (ask 30 (leaf 7) (ask 50 (leaf 7) (leaf 5)))

private def part3_9 : Tree :=
  (ask 50 (ask 75 (leaf 7) (leaf 5)) (leaf 5))

private def part3_10 : Tree :=
  (ask 19 (ask 23 (leaf 7) (ask 58 (leaf 7) (ask 93 (leaf 7) (leaf 5)))) (ask 54 (leaf 7) (ask 89 (leaf 7) (leaf 5))))

private def part3_11 : Tree :=
  (ask 23 (leaf 7) (ask 68 (leaf 7) (leaf 5)))

private def part3_12 : Tree :=
  (ask 68 (ask 78 (leaf 7) (leaf 5)) (leaf 5))

private def part3_13 : Tree :=
  (ask 33 (leaf 7) (ask 68 (leaf 7) (leaf 5)))

private def part3_14 : Tree :=
  (ask 3 (ask 10 (ask 4 (ask 6 part3_2 part3_3) (ask 49 part3_4 part3_5)) (ask 15 (ask 19 part3_6 part3_7) (ask 40 part3_8 part3_9))) (ask 17 (ask 33 (ask 15 part3_10 part3_8) (ask 43 part3_11 part3_12)) (ask 63 (leaf 7) (ask 23 (leaf 7) part3_13))))

private def part3_15 : Tree :=
  (ask 19 (ask 26 (leaf 7) (ask 36 (leaf 7) (ask 71 (leaf 7) (leaf 5)))) (ask 29 (leaf 7) (ask 54 (leaf 7) (leaf 5))))

private def part3_16 : Tree :=
  (ask 15 (leaf 7) (ask 45 (leaf 7) (leaf 5)))

private def part3_17 : Tree :=
  (ask 58 (leaf 7) (leaf 5))

private def part3_18 : Tree :=
  (ask 4 (leaf 5) (leaf 3))

private def part3_19 : Tree :=
  (ask 121 (ask 17 (ask 3 (ask 10 part3_15 part3_16) (ask 23 (leaf 7) part3_17)) (leaf 7)) (ask 26 (ask 106 (leaf 7) (ask 61 (leaf 7) part3_18)) (ask 61 (ask 36 (leaf 7) (leaf 5)) (leaf 5))))

private def part3_20 : Tree :=
  (ask 44 (leaf 7) (ask 79 (leaf 7) (ask 114 (leaf 7) (leaf 5))))

private def part3_21 : Tree :=
  (ask 92 (leaf 7) (ask 127 (leaf 7) (leaf 5)))

private def part3_22 : Tree :=
  (ask 93 (leaf 7) (leaf 5))

private def part3_23 : Tree :=
  (ask 16 (ask 15 (ask 23 (ask 22 part3_20 part3_21) (ask 58 (leaf 7) part3_22)) (ask 50 (leaf 7) (ask 85 (leaf 7) (leaf 5)))) (ask 36 (leaf 7) (ask 51 (leaf 7) (leaf 5))))

private def part3_24 : Tree :=
  (ask 37 (ask 72 (leaf 7) (ask 162 (leaf 7) (ask 3 (leaf 5) (leaf 3)))) (ask 22 (ask 72 (leaf 7) (leaf 5)) (leaf 5)))

private def part3_25 : Tree :=
  (ask 58 (leaf 7) (ask 93 (leaf 7) (leaf 5)))

private def part3_26 : Tree :=
  (ask 89 (leaf 7) (leaf 5))

private def part3_27 : Tree :=
  (ask 12 (ask 16 (ask 19 (ask 23 part3_6 part3_25) (ask 54 (leaf 7) part3_26)) (ask 26 (leaf 7) (ask 51 (leaf 7) (leaf 5)))) (ask 37 (leaf 7) (ask 47 (leaf 7) (leaf 5))))

private def part3_28 : Tree :=
  (ask 58 (ask 23 (leaf 7) (ask 128 (leaf 7) (ask 11 (leaf 5) (leaf 3)))) (ask 23 (ask 93 (leaf 7) (leaf 5)) (leaf 5)))

private def part3_29 : Tree :=
  (ask 58 (ask 93 (leaf 7) (ask 33 (leaf 7) (leaf 5))) (ask 33 (ask 68 (leaf 7) (leaf 5)) (leaf 5)))

private def part3_30 : Tree :=
  (ask 33 (ask 58 (ask 68 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5))

private def part3_31 : Tree :=
  (ask 26 (leaf 7) (ask 61 (leaf 7) (ask 96 (leaf 7) (leaf 5))))

private def part3_32 : Tree :=
  (ask 54 (leaf 7) (ask 89 (leaf 7) (leaf 5)))

private def part3_33 : Tree :=
  (ask 85 (leaf 7) (leaf 5))

private def part3_34 : Tree :=
  (ask 8 (ask 12 (ask 15 (ask 19 part3_31 part3_32) (ask 50 (leaf 7) part3_33)) (ask 22 (leaf 7) (ask 47 (leaf 7) (leaf 5)))) (ask 68 (leaf 7) (ask 43 (leaf 7) (leaf 5))))

private def part3_35 : Tree :=
  (ask 89 (ask 54 (leaf 7) (ask 159 (leaf 7) (ask 3 (leaf 5) (leaf 3)))) (ask 19 (ask 54 (leaf 7) (leaf 5)) (leaf 5)))

private def part3_36 : Tree :=
  (ask 8 (ask 78 (leaf 7) (ask 183 (leaf 7) (ask 6 (leaf 5) (leaf 3)))) (ask 43 (ask 78 (leaf 7) (leaf 5)) (leaf 5)))

private def part3_37 : Tree :=
  (ask 42 (ask 63 (ask 84 (leaf 7) (leaf 5)) (ask 6 (leaf 5) (leaf 3))) (leaf 3))

private def part3_38 : Tree :=
  (ask 33 (ask 19 (leaf 7) (ask 29 (leaf 7) (leaf 5))) (ask 78 (leaf 7) (ask 24 (leaf 5) (leaf 3))))

private def part3_39 : Tree :=
  (ask 19 (ask 29 (leaf 7) (leaf 5)) (leaf 5))

private def part3_40 : Tree :=
  (ask 29 (ask 54 (leaf 7) (leaf 5)) (leaf 5))

private def part3_41 : Tree :=
  (ask 9 (ask 8 (ask 12 (ask 16 part3_14 part3_19) (ask 57 part3_23 part3_24)) (ask 63 (ask 68 part3_27 part3_28) (ask 23 part3_29 part3_30))) (ask 49 (ask 33 (ask 99 part3_34 part3_35) (ask 99 part3_36 part3_37)) (ask 154 (ask 119 part3_38 part3_39) (ask 19 part3_40 (leaf 5)))))

private def part3_42 : Tree :=
  (ask 33 (leaf 7) (ask 68 (leaf 7) (ask 103 (leaf 7) (leaf 5))))

private def part3_43 : Tree :=
  (ask 64 (leaf 7) (ask 99 (leaf 7) (leaf 5)))

private def part3_44 : Tree :=
  (ask 96 (leaf 7) (leaf 5))

private def part3_45 : Tree :=
  (ask 19 (ask 22 (ask 26 (ask 29 part3_42 part3_43) (ask 61 (leaf 7) part3_44)) (ask 47 (leaf 7) (ask 57 (leaf 7) (leaf 5)))) (ask 29 (ask 64 (leaf 7) (ask 54 (leaf 7) (leaf 5))) (ask 54 (ask 64 (leaf 7) (leaf 5)) (leaf 5))))

private def part3_46 : Tree :=
  (ask 92 (ask 57 (ask 29 (leaf 7) (ask 64 (leaf 7) (leaf 5))) (ask 162 (leaf 7) (ask 9 (leaf 5) (leaf 3)))) (ask 22 (ask 57 (leaf 7) (leaf 5)) (leaf 5)))

private def part3_47 : Tree :=
  (ask 47 (ask 19 (ask 33 (leaf 7) (ask 68 (leaf 7) (leaf 5))) (ask 54 (leaf 7) (leaf 5))) (ask 77 (leaf 7) (ask 23 (leaf 5) (leaf 3))))

private def part3_48 : Tree :=
  (ask 33 (ask 68 (leaf 7) (leaf 5)) (leaf 5))

private def part3_49 : Tree :=
  (ask 8 (ask 12 (ask 19 (leaf 7) (ask 54 (leaf 7) (leaf 5))) (ask 22 (leaf 7) (leaf 5))) (ask 68 (leaf 7) (ask 4 (leaf 5) (leaf 2))))

private def part3_50 : Tree :=
  (ask 12 (ask 22 (leaf 7) (leaf 5)) (leaf 5))

private def part3_51 : Tree :=
  (ask 22 (ask 47 (leaf 7) (leaf 5)) (leaf 5))

private def part3_52 : Tree :=
  (ask 54 (leaf 7) (leaf 5))

private def part3_53 : Tree :=
  (ask 8 (ask 12 (ask 15 (ask 19 (leaf 7) part3_52) (ask 50 (leaf 7) (leaf 5))) (ask 22 (leaf 7) (leaf 5))) (ask 68 (leaf 7) (ask 17 (leaf 5) (leaf 3))))

private def part3_54 : Tree :=
  (ask 35 (ask 182 (leaf 7) (ask 47 (leaf 7) (ask 8 (leaf 5) (leaf 3)))) (ask 8 (ask 26 (leaf 7) (leaf 3)) (leaf 3)))

private def part3_55 : Tree :=
  (ask 86 (leaf 5) (ask 47 (leaf 7) (ask 8 (leaf 5) (leaf 3))))

private def part3_56 : Tree :=
  (ask 9 (ask 47 (leaf 7) (ask 8 (leaf 5) (leaf 3))) (leaf 7))

private def part3_57 : Tree :=
  (ask 65 (ask 112 (ask 8 (ask 12 part3_45 part3_46) (ask 63 part3_47 part3_48)) (ask 77 (ask 147 part3_49 part3_50) (ask 12 part3_51 (leaf 5)))) (ask 51 (ask 77 (ask 16 part3_53 (leaf 7)) (ask 42 part3_54 part3_55)) (ask 77 (leaf 7) (ask 182 (leaf 7) part3_56))))

private def part3_58 : Tree :=
  (ask 66 (leaf 7) (ask 101 (leaf 7) (leaf 5)))

private def part3_59 : Tree :=
  (ask 82 (leaf 7) (leaf 5))

private def part3_60 : Tree :=
  (ask 26 (ask 24 (ask 12 (ask 31 part3_42 part3_58) (ask 47 (leaf 7) part3_59)) (ask 54 (leaf 7) (ask 59 (leaf 7) (leaf 5)))) (ask 31 (ask 66 (leaf 7) (ask 61 (leaf 7) (leaf 5))) (ask 61 (ask 66 (leaf 7) (leaf 5)) (leaf 5))))

private def part3_61 : Tree :=
  (ask 12 (ask 26 (ask 47 (leaf 7) (ask 82 (leaf 7) (leaf 5))) (ask 61 (leaf 7) (leaf 5))) (ask 47 (ask 82 (leaf 7) (leaf 5)) (leaf 5)))

private def part3_62 : Tree :=
  (ask 31 (ask 17 (ask 24 (leaf 7) (ask 59 (leaf 7) (leaf 5))) (ask 52 (leaf 7) (leaf 5))) (ask 91 (leaf 7) (ask 4 (leaf 5) (leaf 3))))

private def part3_63 : Tree :=
  (ask 24 (ask 59 (leaf 7) (leaf 5)) (leaf 5))

private def part3_64 : Tree :=
  (ask 68 (leaf 7) (leaf 5))

private def part3_65 : Tree :=
  (ask 12 (ask 19 (ask 26 (ask 33 (leaf 7) part3_64) (ask 61 (leaf 7) (leaf 5))) (ask 54 (leaf 7) (leaf 5))) (ask 42 (leaf 7) (ask 6 (leaf 5) (leaf 3))))

private def part3_66 : Tree :=
  (ask 98 (leaf 7) (ask 33 (leaf 7) (leaf 5)))

private def part3_67 : Tree :=
  (ask 12 (ask 19 (ask 33 (leaf 7) (ask 68 (leaf 7) (leaf 5))) (ask 54 (leaf 7) (leaf 5))) (ask 47 (leaf 7) (leaf 5)))

private def part3_68 : Tree :=
  (ask 161 (leaf 7) (ask 2 (leaf 5) (leaf 3)))

private def part3_69 : Tree :=
  (ask 61 (leaf 7) (leaf 5))

private def part3_70 : Tree :=
  (ask 56 (ask 3 (ask 19 (ask 17 part3_60 part3_61) (ask 84 part3_62 part3_63)) (ask 10 (ask 98 part3_65 part3_48) (ask 63 (leaf 7) part3_66))) (ask 91 (ask 126 (ask 26 part3_67 part3_68) (ask 26 part3_69 (leaf 5))) (ask 26 (ask 61 part3_44 (leaf 5)) (leaf 5))))

private def part3_71 : Tree :=
  (ask 12 (ask 26 (ask 40 (leaf 7) (ask 75 (leaf 7) (leaf 5))) (ask 61 (leaf 7) (leaf 5))) (ask 47 (leaf 7) (leaf 5)))

private def part3_72 : Tree :=
  (ask 49 (leaf 7) (ask 10 (leaf 5) (leaf 3)))

private def part3_73 : Tree :=
  (ask 61 (leaf 7) (ask 166 (leaf 7) (ask 10 (leaf 5) (leaf 3))))

private def part3_74 : Tree :=
  (ask 40 (ask 61 (leaf 7) (leaf 3)) (leaf 3))

private def part3_75 : Tree :=
  (ask 49 (ask 56 (leaf 7) (leaf 5)) (ask 3 (leaf 3) (leaf 2)))

private def part3_76 : Tree :=
  (ask 61 (ask 33 (leaf 7) (leaf 5)) (ask 4 (leaf 5) (leaf 3)))

private def part3_77 : Tree :=
  (ask 8 (ask 91 (ask 78 (ask 19 part3_71 part3_72) (leaf 7)) (ask 201 (ask 19 part3_73 part3_74) (ask 43 (leaf 5) part3_75))) (ask 29 (ask 15 (ask 92 part3_76 (leaf 7)) (leaf 7)) (leaf 7)))

private def part3_78 : Tree :=
  (ask 49 (leaf 7) (ask 84 (leaf 7) (ask 119 (leaf 7) (leaf 5))))

private def part3_79 : Tree :=
  (ask 78 (leaf 7) (ask 113 (leaf 7) (leaf 5)))

private def part3_80 : Tree :=
  (ask 106 (leaf 7) (leaf 5))

private def part3_81 : Tree :=
  (ask 15 (ask 22 (ask 36 (ask 43 part3_78 part3_79) (ask 71 (leaf 7) part3_80)) (ask 57 (leaf 7) (ask 92 (leaf 7) (leaf 5)))) (ask 50 (leaf 7) (ask 85 (leaf 7) (leaf 5))))

private def part3_82 : Tree :=
  (ask 49 (ask 84 (leaf 7) (ask 64 (leaf 7) (leaf 5))) (ask 64 (ask 99 (leaf 7) (leaf 5)) (leaf 5)))

private def part3_83 : Tree :=
  (ask 98 (ask 49 (leaf 7) (ask 84 (leaf 7) (leaf 5))) (ask 203 (leaf 7) (ask 29 (leaf 5) (leaf 3))))

private def part3_84 : Tree :=
  (ask 98 (ask 133 (leaf 7) (leaf 5)) (leaf 5))

private def part3_85 : Tree :=
  (ask 49 (ask 63 (ask 91 (leaf 7) (ask 126 (leaf 7) (leaf 5))) (ask 98 (leaf 7) (leaf 5))) (ask 91 (ask 84 (leaf 7) (leaf 5)) (ask 3 (leaf 3) (leaf 2))))

private def part3_86 : Tree :=
  (ask 91 (ask 126 (leaf 7) (leaf 5)) (leaf 5))

private def part3_87 : Tree :=
  (ask 91 (leaf 7) (ask 126 (leaf 7) (leaf 5)))

private def part3_88 : Tree :=
  (ask 56 (ask 63 (ask 70 (leaf 7) (ask 105 (leaf 7) (leaf 5))) (ask 98 (leaf 7) (leaf 5))) (ask 91 (leaf 7) (leaf 5)))

private def part3_89 : Tree :=
  (ask 161 (ask 49 (leaf 7) (leaf 5)) (ask 1 (leaf 3) (leaf 2)))

private def part3_90 : Tree :=
  (ask 77 (leaf 7) (leaf 3))

private def part3_91 : Tree :=
  (ask 161 (ask 105 (leaf 7) (leaf 5)) (ask 1 (leaf 3) (leaf 2)))

private def part3_92 : Tree :=
  (ask 1 (leaf 5) (leaf 2))

private def part3_93 : Tree :=
  (ask 35 (ask 1 (ask 8 (ask 29 part3_81 part3_82) (ask 63 part3_83 part3_84)) (ask 50 (ask 56 part3_85 part3_86) (ask 56 (leaf 7) part3_87))) (ask 175 (ask 182 (ask 119 part3_88 part3_89) (ask 56 part3_90 (leaf 3))) (ask 70 (ask 49 part3_91 (leaf 2)) (ask 17 (leaf 5) part3_92))))

private def part3_94 : Tree :=
  (ask 9 (ask 16 (ask 23 (leaf 7) (ask 58 (leaf 7) (leaf 5))) (ask 51 (leaf 7) (leaf 5))) (ask 84 (leaf 7) (ask 3 (leaf 5) (leaf 3))))

private def part3_95 : Tree :=
  (ask 77 (leaf 7) (ask 182 (leaf 7) (ask 8 (leaf 5) (leaf 3))))

private def part3_96 : Tree :=
  (ask 77 (leaf 7) (leaf 5))

private def part3_97 : Tree :=
  (ask 26 (ask 3 (leaf 5) (leaf 2)) (leaf 7))

private def part3_98 : Tree :=
  (ask 35 (ask 42 (leaf 7) (leaf 5)) (leaf 5))

private def part3_99 : Tree :=
  (ask 40 (ask 145 (ask 112 (ask 2 part3_94 part3_95) (ask 42 part3_96 (leaf 5))) (ask 77 (leaf 7) (ask 147 (leaf 7) part3_97))) (ask 19 (ask 26 (ask 33 part3_98 (leaf 7)) (leaf 7)) (leaf 7)))

private def part3_100 : Tree :=
  (ask 49 (ask 63 (ask 70 (leaf 7) (ask 175 (leaf 7) (leaf 5))) (ask 98 (leaf 7) (leaf 5))) (ask 84 (leaf 7) (leaf 5)))

private def part3_101 : Tree :=
  (ask 182 (leaf 7) (ask 8 (leaf 5) (leaf 3)))

private def part3_102 : Tree :=
  (ask 77 (ask 175 (leaf 7) (leaf 5)) (leaf 3))

private def part3_103 : Tree :=
  (ask 19 (ask 33 (ask 11 (leaf 5) (leaf 3)) (leaf 7)) (leaf 7))

private def part3_104 : Tree :=
  (ask 98 (ask 119 (leaf 7) (leaf 3)) (leaf 3))

private def part3_105 : Tree :=
  (ask 35 (ask 91 (leaf 7) (leaf 5)) (ask 2 (leaf 5) (leaf 3)))

private def part3_106 : Tree :=
  (ask 119 (leaf 7) (leaf 3))

private def part3_107 : Tree :=
  (ask 56 (ask 35 (ask 61 (ask 77 part3_100 part3_101) (leaf 7)) (ask 26 (ask 70 part3_102 (leaf 5)) (ask 77 part3_103 part3_104))) (ask 77 (ask 98 (ask 19 part3_105 (leaf 7)) (ask 35 part3_106 (leaf 3))) (ask 35 (ask 98 part3_106 (leaf 3)) (leaf 3))))

private def part3_108 : Tree :=
  (ask 12 (ask 8 (leaf 5) (leaf 3)) (leaf 7))

private def part3_109 : Tree :=
  (ask 11 (leaf 5) (leaf 3))

private def part3_110 : Tree :=
  (ask 35 (leaf 7) (leaf 2))

private def part3_111 : Tree :=
  (ask 2 (leaf 5) (leaf 3))

private def part3_112 : Tree :=
  (ask 70 (ask 175 (ask 56 (ask 35 (leaf 7) part3_108) (ask 35 part3_90 (leaf 3))) (ask 47 (leaf 5) (ask 33 part3_109 part3_110))) (ask 175 (ask 26 (leaf 5) (ask 35 (leaf 7) part3_111)) (leaf 5)))

private def part3_113 : Tree :=
  (ask 32 (leaf 7) (ask 67 (leaf 7) (ask 102 (leaf 7) (leaf 5))))

private def part3_114 : Tree :=
  (ask 65 (leaf 7) (ask 100 (leaf 7) (leaf 5)))

private def part3_115 : Tree :=
  (ask 88 (leaf 7) (leaf 5))

private def part3_116 : Tree :=
  (ask 9 (ask 16 (ask 18 (ask 30 part3_113 part3_114) (ask 53 (leaf 7) part3_115)) (ask 51 (leaf 7) (ask 86 (leaf 7) (leaf 5)))) (ask 39 (leaf 7) (ask 44 (leaf 7) (leaf 5))))

private def part3_117 : Tree :=
  (ask 30 (ask 65 (leaf 7) (ask 60 (leaf 7) (leaf 5))) (ask 60 (ask 65 (leaf 7) (leaf 5)) (leaf 5)))

private def part3_118 : Tree :=
  (ask 25 (ask 53 (leaf 7) (ask 88 (leaf 7) (leaf 5))) (ask 130 (leaf 7) (ask 13 (leaf 5) (leaf 3))))

private def part3_119 : Tree :=
  (ask 53 (ask 88 (leaf 7) (leaf 5)) (leaf 5))

private def part3_120 : Tree :=
  (ask 16 (ask 30 (leaf 7) (ask 65 (leaf 7) (leaf 5))) (ask 51 (leaf 7) (leaf 5)))

private def part3_121 : Tree :=
  (ask 98 (leaf 7) (ask 5 (leaf 5) (leaf 3)))

private def part3_122 : Tree :=
  (ask 51 (leaf 7) (leaf 5))

private def part3_123 : Tree :=
  (ask 9 (ask 23 (ask 30 (leaf 7) (ask 65 (leaf 7) (leaf 5))) (ask 58 (leaf 7) (leaf 5))) (ask 44 (leaf 7) (leaf 5)))

private def part3_124 : Tree :=
  (ask 91 (leaf 7) (ask 10 (leaf 5) (leaf 3)))

private def part3_125 : Tree :=
  (ask 79 (leaf 7) (ask 184 (leaf 7) (ask 10 (leaf 5) (leaf 3))))

private def part3_126 : Tree :=
  (ask 37 (ask 58 (leaf 7) (leaf 3)) (leaf 3))

private def part3_127 : Tree :=
  (ask 70 (ask 49 (leaf 7) (leaf 5)) (ask 8 (leaf 3) (leaf 2)))

private def part3_128 : Tree :=
  (ask 4 (ask 11 (ask 58 (ask 25 part3_116 part3_117) (ask 18 part3_118 part3_119)) (ask 91 (ask 23 part3_120 part3_121) (ask 16 part3_122 (leaf 5)))) (ask 154 (ask 32 (ask 16 part3_123 part3_124) (leaf 7)) (ask 44 (ask 16 part3_125 part3_126) (ask 172 (leaf 5) part3_127))))

private def part3_129 : Tree :=
  (ask 15 (ask 22 (leaf 7) (ask 57 (leaf 7) (leaf 5))) (ask 50 (leaf 7) (leaf 5)))

private def part3_130 : Tree :=
  (ask 56 (ask 168 (leaf 7) (leaf 5)) (ask 4 (leaf 3) (leaf 2)))

private def part3_131 : Tree :=
  (ask 119 (leaf 7) (leaf 5))

private def part3_132 : Tree :=
  (ask 98 (ask 42 (leaf 7) (leaf 5)) (ask 4 (leaf 3) (leaf 2)))

private def part3_133 : Tree :=
  (ask 8 (leaf 5) (ask 4 (leaf 3) (leaf 2)))

private def part3_134 : Tree :=
  (ask 98 (leaf 7) (ask 4 (leaf 3) (leaf 2)))

private def part3_135 : Tree :=
  (ask 182 (ask 9 (ask 8 (ask 1 part3_129 part3_124) (ask 98 (leaf 7) part3_130)) (ask 49 (leaf 7) (ask 84 (leaf 7) part3_131))) (ask 56 (ask 147 (ask 79 part3_132 (leaf 7)) (ask 42 part3_96 (leaf 5))) (ask 30 (ask 12 (leaf 3) part3_133) (ask 70 part3_134 (leaf 2)))))

private def part3_136 : Tree :=
  (ask 15 (ask 22 (ask 43 (leaf 7) (ask 78 (leaf 7) (leaf 5))) (ask 57 (leaf 7) (leaf 5))) (ask 50 (leaf 7) (leaf 5)))

private def part3_137 : Tree :=
  (ask 22 (leaf 7) (leaf 3))

private def part3_138 : Tree :=
  (ask 91 (ask 168 (leaf 7) (leaf 5)) (leaf 3))

private def part3_139 : Tree :=
  (ask 1 (leaf 5) (leaf 7))

private def part3_140 : Tree :=
  (ask 168 (leaf 7) (leaf 5))

private def part3_141 : Tree :=
  (ask 22 (leaf 5) (leaf 3))

private def part3_142 : Tree :=
  (ask 49 (ask 8 (ask 154 (ask 1 part3_136 part3_124) (ask 1 part3_137 (leaf 3))) (ask 203 (ask 50 part3_138 (leaf 7)) (ask 168 part3_139 (leaf 5)))) (ask 70 (ask 91 (ask 154 part3_140 part3_141) (leaf 3)) (leaf 3)))

private def part3_143 : Tree :=
  (ask 1 (ask 8 (leaf 7) (leaf 5)) (leaf 7))

private def part3_144 : Tree :=
  (ask 2 (leaf 5) (leaf 2))

private def part3_145 : Tree :=
  (ask 168 (ask 49 (ask 203 (ask 70 part3_143 (leaf 3)) (ask 29 (leaf 5) part3_111)) (ask 1 (ask 10 (leaf 5) (leaf 3)) (leaf 3))) (ask 3 (ask 33 (ask 18 (leaf 3) part3_144) (leaf 5)) (leaf 5)))

private def part3_146 : Tree :=
  (ask 22 (ask 29 (leaf 7) (ask 64 (leaf 7) (leaf 5))) (ask 57 (leaf 7) (leaf 5)))

private def part3_147 : Tree :=
  (ask 43 (leaf 7) (leaf 5))

private def part3_148 : Tree :=
  (ask 3 (leaf 5) (leaf 3))

private def part3_149 : Tree :=
  (ask 133 (ask 1 (ask 15 (ask 8 part3_146 part3_147) (ask 105 (leaf 7) part3_148)) (ask 91 (leaf 7) (ask 196 (leaf 7) part3_18))) (ask 168 (ask 49 (ask 70 part3_143 (leaf 3)) (leaf 3)) (ask 8 (ask 1 (leaf 5) (leaf 3)) (leaf 5))))

private def part3_150 : Tree :=
  (ask 3 (leaf 3) (leaf 2))

private def part3_151 : Tree :=
  (ask 168 (ask 133 (ask 1 (ask 8 (leaf 7) (leaf 5)) (leaf 7)) (ask 8 (ask 1 (leaf 5) part3_150) (leaf 5))) (leaf 5))

private def part3_152 : Tree :=
  (ask 133 (ask 203 (ask 1 (ask 8 (leaf 7) (leaf 5)) (leaf 7)) (ask 13 (ask 2 (leaf 5) (leaf 3)) (leaf 5))) (ask 3 (ask 18 (ask 1 (leaf 5) (leaf 3)) (leaf 5)) (leaf 5)))

private def part3_153 : Tree :=
  (ask 3 (ask 13 (ask 23 (ask 2 (leaf 5) (leaf 2)) (leaf 5)) (leaf 5)) (leaf 5))

private def part3_154 : Tree :=
  (ask 28 (ask 5 (ask 1 (ask 2 part3_41 part3_57) (ask 85 part3_70 part3_77)) (ask 140 (ask 12 part3_93 part3_99) (ask 105 part3_107 part3_112))) (ask 63 (ask 133 (ask 2 part3_128 part3_135) (ask 98 part3_142 part3_145)) (ask 98 (ask 203 part3_149 part3_151) (ask 168 part3_152 part3_153))))

private def part3_155 : Tree :=
  (ask 31 (leaf 7) (ask 66 (leaf 7) (ask 101 (leaf 7) (leaf 5))))

private def part3_156 : Tree :=
  (ask 92 (leaf 7) (leaf 5))

private def part3_157 : Tree :=
  (ask 8 (ask 10 (ask 22 (ask 29 part3_155 part3_43) (ask 57 (leaf 7) part3_156)) (ask 45 (leaf 7) (ask 80 (leaf 7) (leaf 5)))) (ask 38 (leaf 7) (ask 43 (leaf 7) (leaf 5))))

private def part3_158 : Tree :=
  (ask 29 (ask 64 (leaf 7) (ask 59 (leaf 7) (leaf 5))) (ask 59 (ask 64 (leaf 7) (leaf 5)) (leaf 5)))

private def part3_159 : Tree :=
  (ask 29 (ask 57 (leaf 7) (ask 92 (leaf 7) (leaf 5))) (ask 134 (leaf 7) (ask 2 (leaf 5) (leaf 3))))

private def part3_160 : Tree :=
  (ask 57 (ask 92 (leaf 7) (leaf 5)) (leaf 5))

private def part3_161 : Tree :=
  (ask 10 (ask 17 (leaf 7) (ask 52 (leaf 7) (leaf 5))) (ask 45 (leaf 7) (leaf 5)))

private def part3_162 : Tree :=
  (ask 84 (leaf 7) (ask 12 (leaf 5) (leaf 3)))

private def part3_163 : Tree :=
  (ask 45 (leaf 7) (leaf 5))

private def part3_164 : Tree :=
  (ask 10 (ask 17 (ask 24 (leaf 7) (ask 59 (leaf 7) (leaf 5))) (ask 52 (leaf 7) (leaf 5))) (ask 45 (leaf 7) (leaf 5)))

private def part3_165 : Tree :=
  (ask 49 (ask 161 (leaf 7) (leaf 5)) (ask 5 (leaf 3) (leaf 2)))

private def part3_166 : Tree :=
  (ask 66 (leaf 7) (leaf 5))

private def part3_167 : Tree :=
  (ask 31 (leaf 7) (leaf 5))

private def part3_168 : Tree :=
  (ask 1 (ask 15 (ask 17 (ask 24 part3_157 part3_158) (ask 22 part3_159 part3_160)) (ask 35 (ask 24 part3_161 part3_162) (ask 10 part3_163 (leaf 5)))) (ask 8 (ask 126 (ask 31 part3_164 part3_165) (ask 31 part3_166 (leaf 5))) (ask 126 (leaf 7) (ask 161 (leaf 7) part3_167))))

private def part3_169 : Tree :=
  (ask 49 (ask 126 (leaf 7) (ask 161 (leaf 7) (leaf 5))) (ask 84 (leaf 7) (leaf 5)))

private def part3_170 : Tree :=
  (ask 98 (leaf 7) (leaf 5))

private def part3_171 : Tree :=
  (ask 42 (leaf 7) (leaf 5))

private def part3_172 : Tree :=
  (ask 5 (leaf 3) (leaf 2))

private def part3_173 : Tree :=
  (ask 105 (leaf 7) (leaf 5))

private def part3_174 : Tree :=
  (ask 189 (ask 98 (leaf 7) (leaf 5)) (ask 1 (leaf 3) (leaf 2)))

private def part3_175 : Tree :=
  (ask 133 (leaf 7) (leaf 5))

private def part3_176 : Tree :=
  (ask 147 (leaf 7) (ask 5 (leaf 3) (leaf 2)))

private def part3_177 : Tree :=
  (ask 9 (leaf 5) (ask 5 (leaf 3) (leaf 2)))

private def part3_178 : Tree :=
  (ask 63 (ask 10 (ask 147 (ask 28 part3_169 part3_170) (ask 189 part3_171 part3_172)) (ask 35 (leaf 7) (ask 70 (leaf 7) part3_173))) (ask 105 (ask 28 (ask 122 part3_174 (leaf 7)) (ask 98 part3_175 (leaf 5))) (ask 133 (ask 17 (leaf 3) part3_176) (ask 1 part3_177 (leaf 2)))))

private def part3_179 : Tree :=
  (ask 1 (ask 29 (ask 43 (leaf 7) (ask 78 (leaf 7) (leaf 5))) (ask 64 (leaf 7) (leaf 5))) (ask 36 (leaf 7) (leaf 5)))

private def part3_180 : Tree :=
  (ask 105 (leaf 7) (ask 3 (leaf 5) (leaf 3)))

private def part3_181 : Tree :=
  (ask 36 (leaf 7) (leaf 3))

private def part3_182 : Tree :=
  (ask 29 (ask 6 (leaf 5) (leaf 3)) (leaf 7))

private def part3_183 : Tree :=
  (ask 63 (leaf 7) (leaf 5))

private def part3_184 : Tree :=
  (ask 6 (leaf 5) (leaf 3))

private def part3_185 : Tree :=
  (ask 42 (ask 8 (ask 147 (ask 15 part3_179 part3_180) (ask 15 part3_181 (leaf 3))) (ask 98 (ask 63 (leaf 7) part3_182) (ask 28 part3_183 (leaf 5)))) (ask 84 (ask 105 (ask 63 part3_96 part3_184) (leaf 3)) (leaf 3)))

private def part3_186 : Tree :=
  (ask 1 (leaf 3) (leaf 2))

private def part3_187 : Tree :=
  (ask 98 (ask 203 (ask 42 (ask 63 (leaf 7) part3_184) (leaf 3)) (ask 28 (ask 9 (leaf 5) part3_186) (leaf 5))) (ask 8 (ask 13 (ask 6 (leaf 5) (leaf 3)) (leaf 5)) (leaf 5)))

private def part3_188 : Tree :=
  (ask 26 (ask 28 (leaf 7) (ask 63 (leaf 7) (leaf 5))) (ask 96 (leaf 7) (leaf 5)))

private def part3_189 : Tree :=
  (ask 47 (leaf 7) (leaf 5))

private def part3_190 : Tree :=
  (ask 103 (leaf 7) (leaf 5))

private def part3_191 : Tree :=
  (ask 196 (leaf 7) (leaf 5))

private def part3_192 : Tree :=
  (ask 15 (leaf 5) (leaf 2))

private def part3_193 : Tree :=
  (ask 49 (ask 161 (leaf 7) (leaf 5)) (leaf 5))

private def part3_194 : Tree :=
  (ask 9 (leaf 3) (leaf 2))

private def part3_195 : Tree :=
  (ask 133 (leaf 7) (ask 3 (leaf 3) (leaf 2)))

private def part3_196 : Tree :=
  (ask 63 (leaf 7) (leaf 2))

private def part3_197 : Tree :=
  (ask 19 (ask 61 (ask 33 (ask 12 part3_188 part3_189) (ask 68 part3_190 (leaf 5))) (ask 161 (ask 28 part3_191 part3_141) (ask 5 (leaf 5) part3_192))) (ask 47 (ask 175 (ask 28 part3_193 part3_141) (ask 3 (leaf 3) part3_194)) (ask 35 (ask 49 (leaf 7) part3_195) (ask 49 part3_196 (leaf 2)))))

private def part3_198 : Tree :=
  (ask 161 (leaf 7) (leaf 5))

private def part3_199 : Tree :=
  (ask 77 (ask 49 (ask 63 (ask 35 part3_198 (leaf 5)) (ask 9 (leaf 5) part3_186)) (ask 5 (ask 11 (leaf 3) (leaf 2)) (leaf 2))) (leaf 2))

private def part3_200 : Tree :=
  (ask 196 (ask 42 (ask 63 (ask 3 part3_167 (leaf 7)) (ask 9 (leaf 5) part3_186)) (leaf 3)) (ask 11 (ask 26 (leaf 3) (ask 4 (leaf 5) (leaf 3))) (ask 26 (ask 4 (leaf 5) (leaf 3)) (leaf 5))))

private def part3_201 : Tree :=
  (ask 26 (ask 16 (ask 19 (ask 15 (leaf 5) part3_186) (leaf 2)) (ask 86 (ask 9 (leaf 5) part3_172) (leaf 5))) (ask 6 (ask 16 (ask 5 (leaf 5) (leaf 2)) (leaf 5)) (leaf 5)))

private def part3_202 : Tree :=
  (ask 23 (ask 30 (leaf 7) (ask 65 (leaf 7) (leaf 5))) (ask 58 (leaf 7) (leaf 5)))

private def part3_203 : Tree :=
  (ask 5 (leaf 5) (leaf 3))

private def part3_204 : Tree :=
  (ask 3 (ask 31 (leaf 7) (leaf 5)) (leaf 7))

private def part3_205 : Tree :=
  (ask 161 (ask 2 (ask 9 (ask 16 part3_202 part3_122) (ask 84 (leaf 7) part3_148)) (ask 77 (leaf 7) (ask 182 (leaf 7) part3_203))) (ask 126 (ask 35 (ask 77 part3_204 (leaf 3)) (leaf 3)) (ask 1 (ask 2 (leaf 5) (leaf 3)) (leaf 5))))

private def part3_206 : Tree :=
  (ask 98 (ask 42 (ask 161 (ask 168 (leaf 7) part3_184) (ask 5 (leaf 5) (leaf 2))) (leaf 3)) (ask 13 (ask 28 (leaf 3) (ask 2 (leaf 5) (leaf 3))) (ask 28 (ask 2 (leaf 5) (leaf 3)) (leaf 5))))

private def part3_207 : Tree :=
  (ask 63 (ask 161 (ask 2 (ask 16 (leaf 7) (leaf 5)) (leaf 7)) (ask 16 (ask 5 (leaf 5) part3_186) (leaf 5))) (ask 5 (ask 15 (leaf 5) (ask 9 (leaf 5) (leaf 2))) (ask 9 (ask 17 (leaf 5) (leaf 2)) (leaf 2))))

private def part3_208 : Tree :=
  (ask 16 (ask 46 (ask 9 (leaf 5) (ask 1 (leaf 3) (leaf 2))) (leaf 5)) (leaf 5))

private def part3_209 : Tree :=
  (ask 191 (ask 16 (ask 51 (ask 23 (leaf 7) (leaf 5)) (ask 9 (leaf 5) (leaf 3))) (ask 22 (leaf 5) (ask 4 (leaf 5) (leaf 3)))) (ask 6 (ask 17 (leaf 5) (ask 5 (leaf 5) (leaf 2))) (leaf 5)))

private def part3_210 : Tree :=
  (ask 30 (leaf 5) (leaf 7))

private def part3_211 : Tree :=
  (ask 135 (ask 20 (leaf 5) (ask 50 (leaf 5) (ask 6 (leaf 3) (leaf 2)))) (ask 37 (ask 17 (leaf 5) (leaf 3)) (ask 9 (leaf 5) (ask 23 (leaf 5) part3_210))))

private def part3_212 : Tree :=
  (ask 56 (ask 91 (ask 168 (ask 3 part3_168 part3_178) (ask 133 part3_185 part3_187)) (ask 126 (ask 105 part3_197 part3_199) (ask 161 part3_200 part3_201))) (ask 196 (ask 91 (ask 63 part3_205 part3_206) (ask 126 part3_207 part3_208)) (ask 2 (ask 86 part3_209 (leaf 5)) (ask 44 (leaf 5) part3_211))))

private def part3_213 : Tree :=
  (ask 42 (leaf 7) (ask 77 (leaf 7) (ask 112 (leaf 7) (leaf 5))))

private def part3_214 : Tree :=
  (ask 88 (leaf 7) (ask 123 (leaf 7) (leaf 5)))

private def part3_215 : Tree :=
  (ask 126 (leaf 7) (leaf 5))

private def part3_216 : Tree :=
  (ask 25 (ask 39 (ask 21 (ask 53 part3_213 part3_214) (ask 91 (leaf 7) part3_215)) (ask 74 (leaf 7) (ask 109 (leaf 7) (leaf 5)))) (ask 60 (leaf 7) (ask 95 (leaf 7) (leaf 5))))

private def part3_217 : Tree :=
  (ask 39 (ask 74 (leaf 7) (ask 109 (leaf 7) (leaf 5))) (ask 74 (ask 109 (leaf 7) (leaf 5)) (leaf 5)))

private def part3_218 : Tree :=
  (ask 74 (ask 67 (leaf 7) (ask 102 (leaf 7) (leaf 5))) (ask 119 (leaf 7) (ask 2 (leaf 5) (leaf 3))))

private def part3_219 : Tree :=
  (ask 67 (ask 102 (leaf 7) (leaf 5)) (leaf 5))

private def part3_220 : Tree :=
  (ask 49 (ask 63 (leaf 7) (ask 133 (leaf 7) (leaf 5))) (ask 119 (leaf 7) (leaf 5)))

private def part3_221 : Tree :=
  (ask 147 (leaf 7) (ask 3 (leaf 5) (leaf 3)))

private def part3_222 : Tree :=
  (ask 21 (ask 49 (ask 63 (leaf 7) (ask 98 (leaf 7) (leaf 5))) (ask 119 (leaf 7) (leaf 5))) (ask 91 (leaf 7) (leaf 5)))

private def part3_223 : Tree :=
  (ask 77 (ask 21 (leaf 7) (leaf 5)) (ask 1 (leaf 3) (leaf 2)))

private def part3_224 : Tree :=
  (ask 18 (ask 4 (ask 5 (leaf 5) (leaf 3)) (leaf 7)) (leaf 7))

private def part3_225 : Tree :=
  (ask 11 (ask 18 (ask 32 (ask 4 part3_216 part3_217) (ask 42 part3_218 part3_219)) (ask 98 (ask 42 part3_220 part3_221) (ask 63 part3_175 (leaf 5)))) (ask 161 (ask 60 (ask 77 part3_222 part3_101) (leaf 7)) (ask 200 (ask 126 part3_223 (leaf 5)) (ask 77 part3_224 part3_104))))

private def part3_226 : Tree :=
  (ask 63 (ask 119 (leaf 7) (ask 1 (ask 29 (leaf 7) (leaf 5)) (leaf 7))) (ask 98 (leaf 7) (leaf 5)))

private def part3_227 : Tree :=
  (ask 91 (leaf 7) (leaf 5))

private def part3_228 : Tree :=
  (ask 8 (leaf 5) (leaf 3))

private def part3_229 : Tree :=
  (ask 2 (ask 9 (leaf 7) (leaf 5)) (leaf 7))

private def part3_230 : Tree :=
  (ask 29 (leaf 7) (leaf 5))

private def part3_231 : Tree :=
  (ask 189 (ask 49 (ask 77 (ask 21 part3_226 part3_227) (ask 182 (leaf 7) part3_228)) (ask 119 (ask 91 part3_229 (leaf 3)) (leaf 5))) (ask 49 (ask 119 (ask 1 part3_230 (leaf 7)) (leaf 5)) (leaf 5)))

private def part3_232 : Tree :=
  (ask 98 (leaf 7) (ask 2 (leaf 5) (leaf 3)))

private def part3_233 : Tree :=
  (ask 196 (leaf 7) (ask 4 (leaf 5) (leaf 3)))

private def part3_234 : Tree :=
  (ask 154 (leaf 7) (leaf 5))

private def part3_235 : Tree :=
  (ask 49 (ask 168 (ask 1 (ask 8 part3_146 part3_232) (ask 91 (leaf 7) part3_233)) (ask 133 (ask 98 (leaf 7) part3_144) (leaf 5))) (ask 119 (ask 91 (ask 133 part3_234 part3_141) (leaf 3)) (ask 10 (leaf 5) (ask 1 (leaf 5) (leaf 3)))))

private def part3_236 : Tree :=
  (ask 98 (ask 168 (ask 49 (ask 133 (leaf 7) (leaf 5)) (ask 1 (leaf 5) (leaf 3))) (leaf 5)) (leaf 5))

private def part3_237 : Tree :=
  (ask 49 (ask 91 (leaf 7) (ask 126 (leaf 7) (leaf 5))) (ask 154 (leaf 7) (leaf 5)))

private def part3_238 : Tree :=
  (ask 21 (ask 63 (leaf 7) (leaf 5)) (leaf 5))

private def part3_239 : Tree :=
  (ask 98 (ask 119 (ask 21 (ask 28 part3_237 part3_183) (ask 91 part3_215 (leaf 5))) (ask 49 (ask 161 part3_234 part3_228) (leaf 5))) (ask 28 (ask 77 (ask 119 part3_238 part3_203) (leaf 3)) (ask 2 (leaf 5) (ask 17 (leaf 5) (leaf 3)))))

private def part3_240 : Tree :=
  (ask 49 (leaf 7) (leaf 5))

private def part3_241 : Tree :=
  (ask 140 (ask 77 (ask 98 (ask 21 part3_240 (leaf 5)) (ask 2 (leaf 5) (leaf 3))) (ask 5 (ask 20 (leaf 5) (leaf 3)) (leaf 3))) (ask 5 (ask 4 (leaf 3) (ask 10 (leaf 3) (leaf 2))) (leaf 3)))

private def part3_242 : Tree :=
  (ask 91 (ask 182 (ask 98 (ask 21 part3_240 (leaf 5)) (ask 2 (leaf 5) (leaf 3))) (ask 6 (leaf 3) (ask 4 (leaf 3) (leaf 2)))) (ask 6 (ask 21 (leaf 3) (ask 2 (leaf 5) (leaf 3))) (ask 5 (leaf 5) (ask 2 (leaf 5) (leaf 3)))))

private def part3_243 : Tree :=
  (ask 6 (leaf 3) (leaf 2))

private def part3_244 : Tree :=
  (ask 21 (ask 30 (ask 20 (leaf 5) (ask 2 (leaf 5) part3_243)) (ask 2 (ask 10 (leaf 5) (leaf 2)) (leaf 2))) (ask 1 (ask 10 (leaf 5) (ask 2 (leaf 5) (leaf 2))) (leaf 5)))

private def part3_245 : Tree :=
  (ask 49 (ask 105 (leaf 7) (ask 140 (leaf 7) (leaf 5))) (ask 154 (leaf 7) (leaf 5)))

private def part3_246 : Tree :=
  (ask 133 (ask 70 (ask 98 (ask 21 part3_245 part3_227) (ask 203 (leaf 7) part3_203)) (ask 105 (ask 140 (leaf 7) (leaf 5)) (leaf 5))) (ask 98 (ask 175 (ask 28 (leaf 7) (leaf 5)) (ask 1 (leaf 5) part3_150)) (leaf 5)))

private def part3_247 : Tree :=
  (ask 70 (leaf 7) (leaf 5))

private def part3_248 : Tree :=
  (ask 189 (ask 161 (ask 98 (ask 49 part3_247 (leaf 5)) (ask 2 (leaf 5) (leaf 3))) (ask 3 (leaf 3) (ask 1 (leaf 3) (leaf 2)))) (ask 27 (ask 17 (leaf 5) (ask 11 (leaf 5) part3_186)) (ask 1 (ask 17 (leaf 5) (leaf 2)) (leaf 2))))

private def part3_249 : Tree :=
  (ask 161 (ask 98 (ask 21 (ask 49 part3_247 (leaf 5)) (leaf 5)) (ask 2 (leaf 5) (leaf 3))) (ask 2 (ask 17 (leaf 5) (ask 32 (leaf 5) (leaf 3))) (ask 17 (ask 32 (leaf 5) (leaf 3)) (leaf 3))))

private def part3_250 : Tree :=
  (ask 2 (ask 21 (leaf 3) (ask 17 (leaf 5) (ask 1 (leaf 3) (leaf 2)))) (leaf 3))

private def part3_251 : Tree :=
  (ask 22 (leaf 7) (leaf 5))

private def part3_252 : Tree :=
  (ask 176 (ask 8 (ask 29 (ask 15 part3_251 (leaf 5)) (ask 23 (leaf 5) (leaf 3))) (ask 11 (ask 26 (leaf 5) (leaf 3)) (leaf 3))) (ask 5 (ask 4 (leaf 3) (ask 10 (leaf 3) (leaf 2))) (leaf 3)))

private def part3_253 : Tree :=
  (ask 15 (ask 5 (ask 20 (leaf 5) (leaf 3)) (leaf 3)) (ask 22 (ask 17 (leaf 5) (ask 13 (leaf 3) (leaf 2))) (ask 78 (ask 8 (leaf 5) (leaf 3)) (ask 29 (leaf 5) (leaf 7)))))

private def part3_254 : Tree :=
  (ask 35 (ask 56 (ask 28 (ask 154 part3_225 part3_231) (ask 63 part3_235 part3_236)) (ask 196 (ask 182 part3_239 part3_241) (ask 126 part3_242 part3_244))) (ask 182 (ask 56 (ask 119 part3_246 part3_248) (ask 77 part3_249 part3_250)) (ask 1 (ask 71 part3_252 (leaf 3)) (ask 141 (leaf 3) part3_253))))

private def part3_255 : Tree :=
  (ask 68 (ask 89 (leaf 7) (ask 159 (leaf 7) (leaf 5))) (ask 103 (leaf 7) (leaf 5)))

private def part3_256 : Tree :=
  (ask 33 (ask 54 (ask 47 (ask 61 part3_255 part3_44) (ask 152 (leaf 7) part3_228)) (ask 89 (ask 159 (leaf 7) part3_148) (leaf 5))) (ask 68 (ask 12 (ask 54 part3_190 part3_184) (leaf 3)) (ask 15 (leaf 5) (ask 6 (leaf 5) (leaf 3)))))

private def part3_257 : Tree :=
  (ask 201 (ask 152 (ask 68 (ask 54 part3_69 (leaf 5)) (ask 2 (leaf 5) (leaf 3))) (ask 4 (leaf 3) (ask 6 (leaf 3) (leaf 2)))) (ask 1 (ask 16 (leaf 3) (ask 2 (leaf 5) (leaf 3))) (ask 5 (leaf 5) (ask 2 (leaf 5) (leaf 3)))))

private def part3_258 : Tree :=
  (ask 152 (ask 26 (ask 33 (ask 5 part3_52 (leaf 5)) (ask 6 (leaf 5) (leaf 3))) (ask 2 (leaf 5) (ask 4 (leaf 3) (leaf 2)))) (ask 4 (ask 10 (leaf 3) (ask 16 (leaf 3) (leaf 2))) (ask 10 (ask 16 (leaf 3) (leaf 2)) (leaf 2))))

private def part3_259 : Tree :=
  (ask 4 (leaf 3) (ask 10 (leaf 3) (ask 16 (leaf 3) (leaf 2))))

private def part3_260 : Tree :=
  (ask 64 (leaf 7) (leaf 5))

private def part3_261 : Tree :=
  (ask 99 (ask 22 (ask 8 (ask 1 part3_260 (leaf 5)) (ask 2 (leaf 5) (leaf 2))) (leaf 2)) (ask 30 (leaf 5) (ask 12 (leaf 5) (ask 2 (leaf 3) (leaf 2)))))

private def part3_262 : Tree :=
  (ask 22 (ask 52 (ask 2 (leaf 5) (ask 4 (leaf 3) (leaf 2))) (leaf 2)) (leaf 2))

private def part3_263 : Tree :=
  (ask 4 (leaf 3) (leaf 2))

private def part3_264 : Tree :=
  (ask 49 (ask 10 (ask 20 (leaf 5) (ask 2 (leaf 5) part3_263)) (ask 2 (ask 20 (leaf 5) (leaf 2)) (leaf 2))) (ask 9 (ask 10 (leaf 5) (ask 2 (leaf 5) (leaf 2))) (leaf 5)))

private def part3_265 : Tree :=
  (ask 15 (leaf 5) (leaf 7))

private def part3_266 : Tree :=
  (ask 57 (ask 17 (ask 2 (leaf 5) (ask 32 (leaf 5) part3_263)) (ask 2 (ask 32 (leaf 5) (leaf 3)) (leaf 3))) (ask 1 (ask 11 (ask 26 (leaf 5) (leaf 3)) (leaf 3)) (ask 22 (ask 2 (leaf 5) (leaf 3)) (ask 8 (leaf 5) part3_265))))

private def part3_267 : Tree :=
  (ask 114 (ask 44 (ask 16 (ask 23 part3_0 (leaf 5)) (ask 10 (leaf 5) (leaf 3))) (ask 5 (leaf 5) (ask 20 (leaf 5) (leaf 3)))) (ask 29 (ask 10 (leaf 5) (ask 20 (leaf 5) (leaf 2))) (leaf 5)))

private def part3_268 : Tree :=
  (ask 20 (ask 10 (leaf 5) (ask 30 (leaf 5) (ask 40 (leaf 5) (leaf 2)))) (ask 30 (ask 50 (leaf 5) (ask 80 (leaf 5) part3_243)) (ask 10 (ask 40 (leaf 5) (leaf 2)) (leaf 2))))

private def part3_269 : Tree :=
  (ask 37 (leaf 5) (leaf 7))

private def part3_270 : Tree :=
  (ask 205 (ask 5 (ask 20 (leaf 5) (ask 50 (leaf 5) part3_263)) (ask 20 (ask 35 (leaf 5) (leaf 3)) (leaf 3))) (ask 30 (ask 5 (ask 20 (leaf 5) (leaf 3)) (leaf 3)) (ask 51 (ask 11 (leaf 5) (leaf 3)) (ask 23 (leaf 5) part3_269))))

private def part3_271 : Tree :=
  (ask 17 (leaf 5) (ask 47 (leaf 5) (ask 77 (leaf 5) (ask 1 (leaf 3) (leaf 2)))))

private def part3_272 : Tree :=
  (ask 47 (leaf 5) (leaf 7))

private def part3_273 : Tree :=
  (ask 187 (ask 27 (ask 2 (leaf 5) (ask 17 (leaf 5) (leaf 3))) (ask 42 (ask 57 (leaf 5) (leaf 3)) (leaf 3))) (ask 40 (ask 15 (leaf 5) (leaf 3)) (ask 26 (leaf 5) (ask 33 (leaf 5) part3_272))))

private def part3_274 : Tree :=
  (ask 40 (leaf 5) (leaf 7))

private def part3_275 : Tree :=
  (ask 110 (ask 10 (leaf 5) (ask 25 (leaf 5) (leaf 3))) (ask 33 (ask 8 (leaf 5) (leaf 2)) (ask 12 (leaf 5) (ask 26 (leaf 5) part3_274))))

private def part3_276 : Tree :=
  (ask 117 (leaf 5) (leaf 7))

private def part3_277 : Tree :=
  (ask 96 (leaf 5) (leaf 7))

private def part3_278 : Tree :=
  (ask 103 (leaf 5) (leaf 7))

private def part3_279 : Tree :=
  (ask 26 (ask 29 (leaf 7) (leaf 5)) (leaf 7))

private def part3_280 : Tree :=
  (ask 8 (ask 68 (leaf 5) (leaf 7)) (ask 40 (ask 110 (leaf 5) (leaf 7)) (ask 47 (ask 117 (leaf 5) (leaf 7)) (leaf 7))))

private def part3_281 : Tree :=
  (ask 12 (ask 47 (leaf 5) (ask 33 (ask 8 (leaf 5) (leaf 3)) (ask 26 (leaf 5) part3_276))) (ask 61 (ask 26 (leaf 5) (ask 103 part3_228 part3_277)) (ask 33 (ask 68 (leaf 5) part3_278) (ask 1 part3_279 part3_280))))

private def part3_282 : Tree :=
  (ask 19 (ask 124 (ask 110 (ask 26 part3_256 part3_257) (ask 47 part3_258 part3_259)) (ask 29 (ask 50 part3_261 part3_262) (ask 155 part3_264 part3_266))) (ask 75 (ask 2 (ask 9 part3_267 (leaf 5)) (ask 65 part3_268 part3_270)) (ask 82 (ask 12 part3_271 part3_273) (ask 5 part3_275 part3_281))))

private def part3_283 : Tree :=
  (ask 59 (leaf 7) (ask 94 (leaf 7) (ask 129 (leaf 7) (leaf 5))))

private def part3_284 : Tree :=
  (ask 108 (leaf 7) (leaf 5))

private def part3_285 : Tree :=
  (ask 15 (ask 36 (ask 38 (ask 57 part3_283 part3_21) (ask 73 (leaf 7) part3_284)) (ask 71 (leaf 7) (ask 106 (leaf 7) (leaf 5)))) (ask 50 (leaf 7) (ask 85 (leaf 7) (leaf 5))))

private def part3_286 : Tree :=
  (ask 64 (ask 134 (leaf 7) (ask 59 (leaf 7) (ask 2 (leaf 5) (leaf 3)))) (ask 99 (ask 134 (leaf 7) (leaf 5)) (leaf 5)))

private def part3_287 : Tree :=
  (ask 64 (ask 57 (leaf 7) (ask 92 (leaf 7) (leaf 5))) (ask 94 (leaf 7) (ask 37 (leaf 5) (leaf 3))))

private def part3_288 : Tree :=
  (ask 23 (ask 9 (leaf 7) (ask 44 (leaf 7) (leaf 5))) (ask 38 (leaf 7) (ask 14 (leaf 5) (leaf 3))))

private def part3_289 : Tree :=
  (ask 23 (ask 58 (leaf 7) (leaf 5)) (leaf 5))

private def part3_290 : Tree :=
  (ask 16 (ask 38 (ask 52 (leaf 7) (leaf 5)) (ask 5 (leaf 5) (leaf 3))) (leaf 7))

private def part3_291 : Tree :=
  (ask 38 (ask 80 (leaf 7) (leaf 3)) (leaf 3))

private def part3_292 : Tree :=
  (ask 16 (ask 9 (ask 23 (leaf 7) (ask 58 (leaf 7) (leaf 5))) (ask 44 (leaf 7) (leaf 5))) (ask 73 (ask 66 (leaf 7) (leaf 5)) (leaf 3)))

private def part3_293 : Tree :=
  (ask 122 (leaf 7) (ask 16 (ask 8 (leaf 5) (leaf 3)) (leaf 7)))

private def part3_294 : Tree :=
  (ask 8 (ask 94 (ask 66 (leaf 7) (leaf 5)) (leaf 3)) (leaf 7))

private def part3_295 : Tree :=
  (ask 73 (ask 94 (leaf 7) (leaf 3)) (leaf 3))

private def part3_296 : Tree :=
  (ask 15 (ask 4 (leaf 5) (leaf 3)) (leaf 7))

private def part3_297 : Tree :=
  (ask 1 (ask 8 (ask 22 (ask 29 part3_285 part3_286) (ask 122 part3_287 part3_160)) (ask 2 (ask 73 part3_288 part3_289) (ask 59 part3_290 part3_291))) (ask 136 (ask 15 (ask 2 part3_292 part3_293) (leaf 7)) (ask 101 (ask 52 part3_294 part3_295) (ask 85 (leaf 5) part3_296))))

private def part3_298 : Tree :=
  (ask 66 (ask 94 (leaf 7) (ask 164 (leaf 7) (leaf 5))) (ask 101 (leaf 7) (leaf 5)))

private def part3_299 : Tree :=
  (ask 73 (leaf 7) (leaf 5))

private def part3_300 : Tree :=
  (ask 122 (leaf 7) (leaf 5))

private def part3_301 : Tree :=
  (ask 2 (leaf 3) (leaf 2))

private def part3_302 : Tree :=
  (ask 129 (ask 59 (ask 52 (ask 38 part3_298 part3_299) (ask 94 part3_300 part3_301)) (ask 94 (ask 164 (leaf 7) part3_111) (leaf 5))) (ask 59 (ask 94 (ask 164 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5)))

private def part3_303 : Tree :=
  (ask 24 (ask 38 (ask 66 (leaf 7) (ask 136 (leaf 7) (leaf 5))) (ask 73 (leaf 7) (leaf 5))) (ask 59 (leaf 7) (leaf 5)))

private def part3_304 : Tree :=
  (ask 157 (leaf 7) (ask 1 (leaf 5) (leaf 3)))

private def part3_305 : Tree :=
  (ask 136 (leaf 7) (leaf 5))

private def part3_306 : Tree :=
  (ask 136 (ask 24 (leaf 7) (leaf 5)) (ask 13 (leaf 5) (leaf 3)))

private def part3_307 : Tree :=
  (ask 13 (leaf 5) (leaf 3))

private def part3_308 : Tree :=
  (ask 25 (leaf 5) (leaf 3))

private def part3_309 : Tree :=
  (ask 115 (ask 94 (ask 206 (ask 52 part3_303 part3_304) (ask 66 part3_305 (leaf 5))) (ask 59 (ask 52 part3_306 (leaf 3)) (ask 25 (leaf 5) part3_307))) (ask 52 (ask 73 (ask 94 part3_166 part3_308) (leaf 3)) (leaf 3)))

private def part3_310 : Tree :=
  (ask 171 (ask 206 (ask 52 (ask 94 part3_166 part3_307) (leaf 3)) (ask 6 (ask 21 (leaf 3) part3_111) (ask 5 (leaf 5) part3_111))) (ask 6 (ask 25 (leaf 5) (ask 13 (leaf 5) part3_194)) (leaf 5)))

private def part3_311 : Tree :=
  (ask 24 (ask 122 (leaf 7) (ask 192 (leaf 7) (leaf 5))) (ask 94 (leaf 7) (leaf 5)))

private def part3_312 : Tree :=
  (ask 206 (leaf 7) (ask 2 (leaf 5) (leaf 3)))

private def part3_313 : Tree :=
  (ask 192 (leaf 7) (leaf 5))

private def part3_314 : Tree :=
  (ask 24 (ask 122 (leaf 7) (leaf 5)) (leaf 5))

private def part3_315 : Tree :=
  (ask 59 (ask 31 (ask 157 (ask 101 part3_311 part3_312) (ask 122 part3_313 (leaf 5))) (ask 101 (ask 136 part3_300 part3_18) (leaf 5))) (ask 199 (ask 38 (ask 101 part3_314 part3_203) (leaf 3)) (ask 5 (leaf 5) (ask 35 (leaf 5) part3_194))))

private def part3_316 : Tree :=
  (ask 38 (ask 122 (leaf 7) (leaf 5)) (leaf 5))

private def part3_317 : Tree :=
  (ask 13 (leaf 3) (leaf 2))

private def part3_318 : Tree :=
  (ask 80 (ask 185 (ask 59 (ask 31 part3_316 (leaf 5)) (ask 5 (leaf 5) part3_186)) (ask 9 (ask 15 (leaf 3) part3_186) (ask 1 part3_317 (leaf 2)))) (ask 9 (leaf 3) (ask 15 (leaf 3) (ask 1 (leaf 3) (leaf 2)))))

private def part3_319 : Tree :=
  (ask 32 (ask 24 (leaf 7) (leaf 5)) (ask 8 (leaf 5) (leaf 3)))

private def part3_320 : Tree :=
  (ask 31 (leaf 7) (leaf 3))

private def part3_321 : Tree :=
  (ask 20 (ask 25 (ask 102 (ask 31 part3_319 part3_307) (leaf 5)) (ask 73 (ask 62 part3_320 part3_203) (leaf 3))) (ask 12 (leaf 3) (ask 5 (ask 8 (leaf 5) (leaf 3)) (leaf 3))))

private def part3_322 : Tree :=
  (ask 192 (ask 20 (ask 25 (leaf 5) (ask 13 (leaf 5) part3_194)) (ask 38 (ask 122 (leaf 7) part3_203) (leaf 3))) (ask 12 (ask 5 (leaf 5) (ask 8 (leaf 5) (leaf 3))) (leaf 5)))

private def part3_323 : Tree :=
  (ask 9 (ask 30 (leaf 7) (ask 65 (leaf 7) (leaf 5))) (ask 44 (leaf 7) (leaf 5)))

private def part3_324 : Tree :=
  (ask 136 (leaf 7) (ask 4 (leaf 5) (leaf 3)))

private def part3_325 : Tree :=
  (ask 80 (ask 17 (leaf 7) (leaf 5)) (ask 4 (leaf 3) (leaf 2)))

private def part3_326 : Tree :=
  (ask 24 (leaf 7) (leaf 5))

private def part3_327 : Tree :=
  (ask 59 (ask 45 (ask 2 (ask 16 part3_323 part3_324) (ask 122 (leaf 7) part3_325)) (ask 80 (ask 115 (leaf 7) (leaf 5)) (leaf 5))) (ask 94 (ask 17 (ask 80 part3_326 part3_109) (leaf 3)) (ask 8 (leaf 5) (ask 2 (leaf 5) (leaf 3)))))

private def part3_328 : Tree :=
  (ask 192 (ask 136 (ask 17 (ask 94 part3_163 part3_141) (ask 8 (leaf 5) (leaf 3))) (ask 6 (leaf 3) (ask 12 (leaf 3) (leaf 2)))) (ask 18 (ask 28 (leaf 5) (ask 16 (leaf 5) part3_243)) (ask 6 (ask 8 (leaf 5) (leaf 2)) (leaf 2))))

private def part3_329 : Tree :=
  (ask 101 (ask 52 (ask 94 (ask 45 part3_166 (leaf 5)) (ask 22 (leaf 5) (leaf 3))) (ask 13 (ask 28 (leaf 5) (leaf 3)) (leaf 3))) (ask 6 (ask 21 (leaf 3) (ask 8 (leaf 5) (leaf 3))) (ask 8 (leaf 5) (ask 23 (leaf 5) (leaf 3)))))

private def part3_330 : Tree :=
  (ask 6 (leaf 3) (ask 36 (leaf 3) (ask 28 (leaf 5) (ask 12 (leaf 3) (leaf 2)))))

private def part3_331 : Tree :=
  (ask 22 (ask 8 (ask 64 (ask 15 (leaf 7) (leaf 5)) (ask 13 (leaf 5) (leaf 3))) (ask 2 (leaf 5) (leaf 3))) (ask 16 (ask 31 (leaf 5) (leaf 3)) (leaf 3)))

private def part3_332 : Tree :=
  (ask 6 (leaf 3) (ask 12 (leaf 3) (ask 18 (leaf 3) (leaf 2))))

private def part3_333 : Tree :=
  (ask 29 (leaf 5) (leaf 7))

private def part3_334 : Tree :=
  (ask 36 (ask 9 (leaf 3) (ask 15 (leaf 3) (ask 21 (leaf 3) (leaf 2)))) (ask 15 (ask 25 (ask 40 (leaf 5) (leaf 3)) (leaf 3)) (ask 8 (ask 13 (leaf 5) (leaf 3)) (ask 57 part3_141 part3_333))))

private def part3_335 : Tree :=
  (ask 10 (ask 17 (ask 31 (ask 24 part3_297 part3_302) (ask 101 part3_309 part3_310)) (ask 52 (ask 143 part3_315 part3_318) (ask 27 part3_321 part3_322))) (ask 73 (ask 31 (ask 52 part3_327 part3_328) (ask 178 part3_329 part3_330)) (ask 1 (ask 106 part3_331 part3_332) (ask 141 (leaf 3) part3_334))))

private def part3_336 : Tree :=
  (ask 61 (ask 82 (leaf 7) (ask 152 (leaf 7) (leaf 5))) (ask 96 (leaf 7) (leaf 5)))

private def part3_337 : Tree :=
  (ask 1 (leaf 5) (leaf 3))

private def part3_338 : Tree :=
  (ask 14 (leaf 5) (leaf 3))

private def part3_339 : Tree :=
  (ask 26 (ask 47 (ask 40 (ask 54 part3_336 part3_26) (ask 145 (leaf 7) part3_337)) (ask 82 (ask 152 (leaf 7) part3_203) (leaf 5))) (ask 61 (ask 5 (ask 47 part3_44 part3_338) (leaf 3)) (ask 8 (leaf 5) (ask 5 (leaf 5) (leaf 3)))))

private def part3_340 : Tree :=
  (ask 194 (ask 145 (ask 61 (ask 47 part3_52 (leaf 5)) (ask 10 (leaf 5) (leaf 3))) (ask 9 (leaf 3) (ask 5 (leaf 3) (leaf 2)))) (ask 9 (ask 24 (leaf 3) (ask 5 (leaf 5) (leaf 3))) (ask 8 (leaf 5) (ask 5 (leaf 5) (leaf 3)))))

private def part3_341 : Tree :=
  (ask 145 (ask 19 (ask 26 (ask 33 part3_189 (leaf 5)) (ask 14 (leaf 5) (leaf 3))) (ask 25 (leaf 5) (ask 9 (leaf 3) (leaf 2)))) (ask 9 (ask 15 (leaf 3) (ask 21 (leaf 3) (leaf 2))) (ask 15 (ask 21 (leaf 3) (leaf 2)) (leaf 2))))

private def part3_342 : Tree :=
  (ask 9 (leaf 3) (ask 15 (leaf 3) (ask 21 (leaf 3) (leaf 2))))

private def part3_343 : Tree :=
  (ask 57 (leaf 7) (leaf 5))

private def part3_344 : Tree :=
  (ask 92 (ask 15 (ask 1 (ask 29 part3_343 (leaf 5)) (ask 5 (leaf 5) (leaf 2))) (leaf 2)) (ask 23 (leaf 5) (ask 5 (leaf 5) (ask 1 (leaf 3) (leaf 2)))))

private def part3_345 : Tree :=
  (ask 15 (ask 45 (ask 25 (leaf 5) (ask 9 (leaf 3) (leaf 2))) (leaf 2)) (leaf 2))

private def part3_346 : Tree :=
  (ask 42 (ask 33 (ask 13 (leaf 5) (ask 25 (leaf 5) part3_194)) (ask 5 (ask 13 (leaf 5) (leaf 2)) (leaf 2))) (ask 2 (ask 13 (leaf 5) (ask 5 (leaf 5) (leaf 2))) (leaf 5)))

private def part3_347 : Tree :=
  (ask 50 (ask 10 (ask 25 (leaf 5) (ask 55 (leaf 5) part3_172)) (ask 25 (ask 40 (leaf 5) (leaf 3)) (leaf 3))) (ask 15 (ask 10 (ask 25 (leaf 5) (leaf 3)) (leaf 3)) (ask 36 (ask 1 (leaf 5) (leaf 3)) (ask 8 (leaf 5) part3_333))))

private def part3_348 : Tree :=
  (ask 102 (leaf 7) (leaf 5))

private def part3_349 : Tree :=
  (ask 137 (ask 67 (ask 39 (ask 11 part3_348 (leaf 5)) (ask 15 (leaf 5) (leaf 3))) (ask 10 (leaf 5) (ask 40 (leaf 5) (leaf 3)))) (ask 2 (ask 5 (leaf 5) (ask 15 (leaf 5) (leaf 2))) (leaf 5)))

private def part3_350 : Tree :=
  (ask 13 (ask 23 (leaf 5) (ask 33 (leaf 5) (ask 43 (leaf 5) (leaf 2)))) (ask 23 (ask 43 (leaf 5) (ask 73 (leaf 5) part3_172)) (ask 33 (ask 43 (leaf 5) (leaf 2)) (leaf 2))))

private def part3_351 : Tree :=
  (ask 60 (leaf 5) (leaf 7))

private def part3_352 : Tree :=
  (ask 18 (ask 28 (ask 13 (leaf 5) (ask 43 (leaf 5) part3_172)) (ask 13 (ask 43 (leaf 5) (leaf 3)) (leaf 3))) (ask 11 (ask 1 (ask 16 (leaf 5) (leaf 3)) (leaf 3)) (ask 53 (ask 13 (leaf 5) (leaf 3)) (ask 4 (leaf 5) part3_351))))

private def part3_353 : Tree :=
  (ask 10 (leaf 5) (ask 40 (leaf 5) (ask 70 (leaf 5) (ask 6 (leaf 3) (leaf 2)))))

private def part3_354 : Tree :=
  (ask 180 (ask 20 (ask 10 (leaf 5) (ask 25 (leaf 5) (leaf 3))) (ask 35 (ask 50 (leaf 5) (leaf 3)) (leaf 3))) (ask 33 (ask 8 (leaf 5) (leaf 3)) (ask 19 (leaf 5) (ask 26 (leaf 5) part3_274))))

private def part3_355 : Tree :=
  (ask 61 (leaf 5) (leaf 7))

private def part3_356 : Tree :=
  (ask 131 (ask 1 (leaf 5) (ask 16 (leaf 5) (leaf 3))) (ask 40 (ask 5 (leaf 5) (leaf 2)) (ask 19 (leaf 5) (ask 33 (leaf 5) part3_355))))

private def part3_357 : Tree :=
  (ask 54 (leaf 5) (leaf 7))

private def part3_358 : Tree :=
  (ask 5 (leaf 5) (leaf 7))

private def part3_359 : Tree :=
  (ask 110 (leaf 5) (leaf 7))

private def part3_360 : Tree :=
  (ask 61 (ask 22 (leaf 7) (leaf 5)) (leaf 7))

private def part3_361 : Tree :=
  (ask 8 (ask 103 (leaf 5) (leaf 7)) (ask 40 (ask 110 (leaf 5) (leaf 7)) (ask 54 (ask 89 (leaf 5) (leaf 7)) (leaf 7))))

private def part3_362 : Tree :=
  (ask 19 (ask 89 (leaf 5) (ask 40 (ask 5 (leaf 5) (leaf 3)) (ask 33 (leaf 5) part3_357))) (ask 33 (ask 103 (leaf 5) (ask 138 part3_307 part3_358)) (ask 5 (ask 40 (leaf 5) part3_359) (ask 1 part3_360 part3_361))))

private def part3_363 : Tree :=
  (ask 12 (ask 117 (ask 103 (ask 19 part3_339 part3_340) (ask 40 part3_341 part3_342)) (ask 22 (ask 43 part3_344 part3_345) (ask 148 part3_346 part3_347))) (ask 68 (ask 25 (ask 32 part3_349 (leaf 5)) (ask 88 part3_350 part3_352)) (ask 75 (ask 5 part3_353 part3_354) (ask 26 part3_356 part3_362))))

private def part3_364 : Tree :=
  (ask 8 (ask 22 (ask 29 (leaf 7) (ask 64 (leaf 7) (leaf 5))) (ask 57 (leaf 7) (leaf 5))) (ask 88 (leaf 7) (leaf 5)))

private def part3_365 : Tree :=
  (ask 46 (leaf 7) (ask 81 (leaf 7) (leaf 5)))

private def part3_366 : Tree :=
  (ask 137 (leaf 7) (leaf 5))

private def part3_367 : Tree :=
  (ask 123 (leaf 7) (leaf 5))

private def part3_368 : Tree :=
  (ask 46 (leaf 7) (leaf 5))

private def part3_369 : Tree :=
  (ask 11 (ask 18 (ask 32 (ask 1 part3_364 part3_365) (ask 102 part3_366 (leaf 5))) (ask 88 (ask 102 part3_367 part3_184) (leaf 5))) (ask 81 (ask 32 (ask 18 part3_368 (leaf 5)) (ask 14 (leaf 5) (leaf 3))) (leaf 5)))

private def part3_370 : Tree :=
  (ask 39 (leaf 7) (leaf 5))

private def part3_371 : Tree :=
  (ask 74 (ask 46 (ask 18 (ask 32 part3_370 (leaf 5)) (leaf 5)) (ask 10 (leaf 5) (leaf 3))) (ask 10 (leaf 5) (ask 20 (leaf 5) (leaf 2))))

private def part3_372 : Tree :=
  (ask 32 (leaf 7) (leaf 5))

private def part3_373 : Tree :=
  (ask 172 (ask 4 (ask 11 (ask 18 part3_372 (leaf 5)) (leaf 5)) (ask 10 (leaf 5) (leaf 3))) (ask 10 (ask 40 (leaf 5) (ask 55 (leaf 5) (leaf 3))) (ask 40 (ask 55 (leaf 5) (leaf 3)) (leaf 3))))

private def part3_374 : Tree :=
  (ask 55 (leaf 5) (ask 85 (leaf 5) (ask 115 (leaf 5) (ask 9 (leaf 3) (leaf 2)))))

private def part3_375 : Tree :=
  (ask 103 (ask 26 (ask 47 (ask 19 part3_64 (leaf 5)) (ask 11 (leaf 5) (leaf 3))) (ask 5 (ask 20 (leaf 5) (leaf 3)) (leaf 3))) (ask 63 (ask 18 (leaf 3) (ask 5 (leaf 5) (leaf 3))) (ask 5 (leaf 5) (ask 35 (leaf 5) part3_194))))

private def part3_376 : Tree :=
  (ask 5 (ask 15 (leaf 5) (ask 35 (leaf 5) (ask 55 (leaf 5) (leaf 2)))) (ask 15 (ask 35 (leaf 5) (ask 65 (leaf 5) part3_194)) (ask 35 (ask 55 (leaf 5) (leaf 2)) (leaf 2))))

private def part3_377 : Tree :=
  (ask 75 (leaf 5) (leaf 7))

private def part3_378 : Tree :=
  (ask 110 (ask 15 (leaf 5) (ask 35 (leaf 5) (ask 55 (leaf 5) (leaf 2)))) (ask 40 (ask 20 (leaf 5) (ask 35 (leaf 5) (leaf 3))) (ask 54 (ask 14 (leaf 5) (leaf 3)) (ask 26 (leaf 5) part3_377))))

private def part3_379 : Tree :=
  (ask 113 (ask 1 (ask 22 (ask 8 part3_230 (leaf 5)) (ask 16 (leaf 5) (leaf 3))) (ask 10 (ask 40 (leaf 5) (leaf 3)) (leaf 3))) (ask 33 (ask 18 (leaf 3) (ask 5 (leaf 5) (leaf 3))) (ask 5 (leaf 5) (ask 35 (leaf 5) part3_194))))

private def part3_380 : Tree :=
  (ask 55 (ask 5 (leaf 5) (ask 35 (leaf 5) (ask 65 (leaf 5) (leaf 2)))) (ask 75 (ask 85 (leaf 5) (ask 115 (leaf 5) part3_194)) (ask 5 (ask 35 (leaf 5) (leaf 2)) (leaf 2))))

private def part3_381 : Tree :=
  (ask 5 (ask 35 (ask 55 (leaf 5) (ask 11 (leaf 3) (leaf 2))) (leaf 2)) (leaf 2))

private def part3_382 : Tree :=
  (ask 50 (leaf 5) (leaf 7))

private def part3_383 : Tree :=
  (ask 85 (ask 5 (leaf 5) (ask 35 (leaf 5) (leaf 2))) (ask 78 (ask 9 (ask 21 (leaf 3) (leaf 2)) (leaf 2)) (ask 36 (ask 1 (leaf 5) (leaf 2)) (ask 29 (leaf 5) part3_382))))

private def part3_384 : Tree :=
  (ask 53 (leaf 5) (leaf 7))

private def part3_385 : Tree :=
  (ask 102 (ask 9 (ask 15 (leaf 3) (ask 21 (leaf 3) (leaf 2))) (ask 15 (ask 21 (leaf 3) (leaf 2)) (leaf 2))) (ask 60 (ask 55 (leaf 5) (ask 9 (leaf 3) (leaf 2))) (ask 11 (ask 1 (leaf 5) (leaf 3)) (ask 4 (leaf 5) part3_384))))

private def part3_386 : Tree :=
  (ask 165 (leaf 5) (leaf 7))

private def part3_387 : Tree :=
  (ask 95 (ask 10 (ask 40 (leaf 5) (ask 55 (leaf 5) (leaf 3))) (ask 40 (ask 55 (leaf 5) (leaf 3)) (leaf 3))) (ask 102 (ask 9 (leaf 3) (ask 15 (leaf 3) (leaf 2))) (ask 39 (ask 4 (leaf 5) (leaf 3)) (ask 11 (leaf 5) part3_386))))

private def part3_388 : Tree :=
  (ask 46 (leaf 5) (leaf 7))

private def part3_389 : Tree :=
  (ask 58 (leaf 7) (ask 22 (leaf 5) (leaf 3)))

private def part3_390 : Tree :=
  (ask 39 (ask 19 (leaf 5) (leaf 3)) (leaf 7))

private def part3_391 : Tree :=
  (ask 46 (ask 81 (leaf 5) (leaf 7)) (ask 95 (ask 165 (leaf 5) (leaf 7)) (leaf 7)))

private def part3_392 : Tree :=
  (ask 11 (ask 81 (ask 1 (leaf 5) (ask 16 (leaf 5) (leaf 3))) (ask 53 (leaf 3) (ask 74 part3_18 part3_388))) (ask 4 (ask 39 (leaf 5) (ask 74 (leaf 5) (leaf 7))) (ask 2 (ask 32 part3_389 (leaf 7)) (ask 9 part3_390 part3_391))))

private def part3_393 : Tree :=
  (ask 25 (ask 53 (ask 67 (ask 4 part3_369 part3_371) (ask 137 part3_373 part3_374)) (ask 12 (ask 33 part3_375 part3_376) (ask 5 (leaf 5) part3_378))) (ask 130 (ask 15 (ask 57 part3_379 part3_380) (ask 8 part3_381 part3_383)) (ask 18 (ask 207 part3_342 part3_385) (ask 60 part3_387 part3_392))))

private def part3_394 : Tree :=
  (ask 10 (leaf 5) (leaf 3))

private def part3_395 : Tree :=
  (ask 11 (leaf 3) (leaf 2))

private def part3_396 : Tree :=
  (ask 54 (ask 89 (ask 33 (ask 61 (leaf 7) part3_394) (ask 15 (leaf 5) part3_395)) (leaf 2)) (ask 29 (leaf 3) (ask 15 (leaf 5) (ask 11 (leaf 3) (leaf 2)))))

private def part3_397 : Tree :=
  (ask 35 (ask 65 (ask 15 (leaf 5) (ask 11 (leaf 3) (leaf 2))) (leaf 2)) (leaf 2))

private def part3_398 : Tree :=
  (ask 33 (leaf 5) (leaf 7))

private def part3_399 : Tree :=
  (ask 40 (ask 1 (ask 13 (ask 19 (leaf 3) (leaf 2)) (leaf 2)) (leaf 2)) (ask 12 (ask 17 (ask 27 (leaf 5) (leaf 2)) (leaf 2)) (ask 26 (ask 21 (leaf 5) part3_395) (ask 19 (leaf 5) part3_398))))

private def part3_400 : Tree :=
  (ask 17 (ask 11 (leaf 3) (ask 23 (leaf 3) (ask 29 (leaf 3) (leaf 2)))) (ask 185 (ask 47 (leaf 3) (ask 25 (leaf 5) part3_395)) (ask 47 (ask 19 (leaf 7) part3_395) (leaf 2))))

private def part3_401 : Tree :=
  (ask 1 (leaf 5) (ask 11 (leaf 3) (leaf 2)))

private def part3_402 : Tree :=
  (ask 73 (leaf 5) (leaf 7))

private def part3_403 : Tree :=
  (ask 10 (ask 11 (ask 17 (ask 23 (leaf 3) (leaf 2)) (leaf 2)) (leaf 2)) (ask 59 (ask 35 (leaf 3) (ask 19 (leaf 5) part3_395)) (ask 40 (leaf 2) (ask 206 part3_401 part3_402))))

private def part3_404 : Tree :=
  (ask 185 (ask 17 (ask 10 (ask 15 (leaf 5) (leaf 3)) (leaf 3)) (ask 25 (leaf 5) (ask 55 (leaf 5) part3_172))) (ask 10 (ask 5 (ask 15 (leaf 5) (leaf 2)) (leaf 2)) (ask 164 (ask 19 (leaf 5) part3_172) (ask 31 (leaf 5) part3_402))))

private def part3_405 : Tree :=
  (ask 66 (leaf 5) (leaf 7))

private def part3_406 : Tree :=
  (ask 143 (leaf 5) (leaf 7))

private def part3_407 : Tree :=
  (ask 31 (ask 22 (leaf 7) (leaf 5)) (leaf 7))

private def part3_408 : Tree :=
  (ask 8 (ask 108 (leaf 5) (leaf 7)) (ask 10 (ask 115 (leaf 5) (leaf 7)) (ask 59 (ask 94 (leaf 5) (leaf 7)) (leaf 7))))

private def part3_409 : Tree :=
  (ask 24 (ask 129 (ask 4 (leaf 5) (ask 19 (leaf 5) (leaf 3))) (ask 66 (ask 1 (leaf 5) (leaf 2)) (ask 59 (leaf 5) part3_402))) (ask 101 (ask 31 (leaf 5) (ask 143 part3_307 part3_405)) (ask 73 (ask 108 (leaf 5) part3_406) (ask 1 part3_407 part3_408))))

private def part3_410 : Tree :=
  (ask 68 (ask 185 (ask 15 (leaf 5) (ask 75 (leaf 5) part3_395)) (ask 75 (ask 33 (leaf 7) part3_192) (leaf 2))) (ask 15 (leaf 5) (ask 25 (leaf 5) (ask 35 (leaf 5) (leaf 2)))))

private def part3_411 : Tree :=
  (ask 19 (leaf 5) (ask 40 (leaf 5) (leaf 7)))

private def part3_412 : Tree :=
  (ask 68 (ask 15 (ask 25 (ask 35 (leaf 5) (leaf 2)) (leaf 2)) (leaf 2)) (ask 145 (ask 35 (leaf 5) (ask 65 (leaf 5) part3_186)) (ask 138 (leaf 2) (ask 26 part3_92 part3_411))))

private def part3_413 : Tree :=
  (ask 115 (leaf 5) (leaf 7))

private def part3_414 : Tree :=
  (ask 164 (ask 19 (ask 9 (leaf 5) (ask 39 (leaf 5) part3_186)) (ask 9 (ask 29 (leaf 5) (leaf 2)) (leaf 2))) (ask 178 (ask 1 (leaf 3) (ask 13 (leaf 3) (leaf 2))) (ask 31 (ask 11 (leaf 5) (leaf 3)) (ask 24 (leaf 5) part3_413))))

private def part3_415 : Tree :=
  (ask 52 (leaf 5) (leaf 7))

private def part3_416 : Tree :=
  (ask 24 (ask 59 (leaf 5) (leaf 7)) (ask 115 (ask 185 (leaf 5) (leaf 7)) (leaf 7)))

private def part3_417 : Tree :=
  (ask 66 (ask 101 (leaf 5) (ask 150 (ask 5 (leaf 5) part3_194) (ask 31 (leaf 5) (leaf 7)))) (ask 150 (ask 115 (leaf 5) (ask 185 (leaf 5) (leaf 7))) (ask 31 (ask 136 part3_184 (leaf 7)) (ask 17 part3_415 part3_416))))

private def part3_418 : Tree :=
  (ask 199 (leaf 5) (ask 94 (ask 9 (leaf 5) (ask 19 (leaf 5) (leaf 2))) (ask 66 (ask 1 (leaf 5) (leaf 3)) (ask 164 part3_18 (leaf 7)))))

private def part3_419 : Tree :=
  (ask 19 (leaf 7) (leaf 3))

private def part3_420 : Tree :=
  (ask 47 (leaf 7) (ask 9 (leaf 3) (leaf 2)))

private def part3_421 : Tree :=
  (ask 15 (leaf 3) (leaf 2))

private def part3_422 : Tree :=
  (ask 17 (leaf 5) (leaf 2))

private def part3_423 : Tree :=
  (ask 31 (leaf 5) (ask 94 (leaf 5) (leaf 7)))

private def part3_424 : Tree :=
  (ask 1 (leaf 5) (ask 9 (leaf 3) (leaf 2)))

private def part3_425 : Tree :=
  (ask 94 (leaf 5) (leaf 7))

private def part3_426 : Tree :=
  (ask 101 (leaf 5) (leaf 7))

private def part3_427 : Tree :=
  (ask 80 (ask 115 (leaf 5) (leaf 7)) (ask 94 (ask 129 (leaf 5) (leaf 7)) (leaf 7)))

private def part3_428 : Tree :=
  (ask 12 (ask 33 (ask 87 (ask 5 part3_419 (leaf 3)) (ask 5 (leaf 7) part3_420)) (ask 108 (ask 9 part3_421 (leaf 2)) (ask 52 part3_422 part3_423))) (ask 54 (ask 199 (leaf 5) (ask 66 part3_424 part3_425)) (ask 31 (ask 66 (leaf 5) part3_426) (ask 66 part3_426 part3_427))))

private def part3_429 : Tree :=
  (ask 78 (leaf 7) (ask 6 (leaf 5) (leaf 3)))

private def part3_430 : Tree :=
  (ask 59 (ask 9 (leaf 5) (leaf 3)) (leaf 7))

private def part3_431 : Tree :=
  (ask 17 (ask 52 (leaf 5) (leaf 7)) (ask 80 (ask 115 (leaf 5) (leaf 7)) (leaf 7)))

private def part3_432 : Tree :=
  (ask 66 (ask 101 (leaf 5) (ask 136 (leaf 5) (ask 171 (leaf 5) (leaf 7)))) (ask 171 (ask 101 (leaf 5) (ask 136 (leaf 5) (leaf 7))) (ask 1 (ask 136 part3_429 (leaf 7)) (ask 29 part3_430 part3_431))))

private def part3_433 : Tree :=
  (ask 9 (leaf 7) (ask 114 (leaf 7) (ask 12 (leaf 5) (leaf 3))))

private def part3_434 : Tree :=
  (ask 16 (ask 58 (leaf 7) (leaf 3)) (leaf 3))

private def part3_435 : Tree :=
  (ask 17 (ask 22 (leaf 5) (leaf 3)) (ask 52 (leaf 2) (leaf 7)))

private def part3_436 : Tree :=
  (ask 52 (leaf 5) (ask 59 (leaf 3) (leaf 7)))

private def part3_437 : Tree :=
  (ask 59 (ask 94 (leaf 5) (leaf 7)) (ask 66 (ask 101 (leaf 5) (leaf 7)) (ask 80 (ask 115 (leaf 5) (leaf 7)) (leaf 7))))

private def part3_438 : Tree :=
  (ask 129 (leaf 5) (leaf 7))

private def part3_439 : Tree :=
  (ask 171 (ask 1 (leaf 5) (leaf 3)) (leaf 7))

private def part3_440 : Tree :=
  (ask 59 (ask 129 (leaf 5) (leaf 7)) (ask 80 (ask 115 (leaf 5) (leaf 7)) (leaf 7)))

private def part3_441 : Tree :=
  (ask 80 (leaf 5) (ask 150 (leaf 5) (leaf 7)))

private def part3_442 : Tree :=
  (ask 86 (ask 101 (ask 1 (leaf 5) (leaf 3)) (leaf 7)) (ask 80 (ask 150 (leaf 5) (leaf 7)) (leaf 7)))

private def part3_443 : Tree :=
  (ask 101 (ask 136 (leaf 5) (ask 171 (leaf 5) (leaf 7))) (ask 136 (ask 171 (leaf 5) (leaf 7)) (leaf 7)))

private def part3_444 : Tree :=
  (ask 115 (ask 150 (leaf 5) (leaf 7)) (leaf 7))

private def part3_445 : Tree :=
  (ask 101 (ask 136 (ask 171 (leaf 5) (leaf 7)) (leaf 7)) (leaf 7))

private def part3_446 : Tree :=
  (ask 17 (ask 52 (ask 87 (leaf 5) (leaf 7)) (leaf 7)) (ask 59 (ask 94 (ask 129 (leaf 5) (leaf 7)) (leaf 7)) (ask 73 (ask 108 part3_406 (leaf 7)) (ask 80 part3_444 part3_445))))

private def part3_447 : Tree :=
  (ask 2 (ask 122 (ask 23 (ask 37 part3_433 part3_434) (ask 157 (leaf 5) part3_435)) (ask 58 (leaf 7) (ask 17 part3_436 part3_437))) (ask 9 (ask 94 (ask 59 (leaf 5) part3_438) (ask 66 part3_439 part3_440)) (ask 65 (ask 115 part3_441 part3_442) (ask 66 part3_443 part3_446))))

private def part3_448 : Tree :=
  (ask 38 (ask 52 (ask 5 (ask 47 part3_396 part3_397) (ask 180 (leaf 2) part3_399)) (ask 122 (ask 5 part3_400 part3_403) (ask 80 part3_404 part3_409))) (ask 10 (ask 80 (ask 5 part3_410 part3_412) (ask 94 part3_414 part3_417)) (ask 24 (ask 59 part3_418 part3_428) (ask 31 part3_432 part3_447))))

private def part3_449 : Tree :=
  (ask 60 (leaf 7) (ask 95 (leaf 7) (ask 165 (leaf 7) (leaf 5))))

private def part3_450 : Tree :=
  (ask 93 (leaf 7) (ask 128 (leaf 7) (leaf 5)))

private def part3_451 : Tree :=
  (ask 9 (ask 16 (ask 32 (ask 58 part3_449 part3_450) (ask 67 (leaf 7) part3_348)) (ask 86 (leaf 7) (ask 121 (leaf 7) (leaf 5)))) (ask 44 (leaf 7) (ask 79 (leaf 7) (leaf 5))))

private def part3_452 : Tree :=
  (ask 86 (ask 156 (leaf 7) (ask 81 (leaf 7) (ask 3 (leaf 5) (leaf 3)))) (ask 16 (ask 121 (leaf 7) (leaf 5)) (leaf 5)))

private def part3_453 : Tree :=
  (ask 86 (ask 58 (leaf 7) (ask 93 (leaf 7) (leaf 5))) (ask 116 (leaf 7) (ask 8 (leaf 5) (leaf 3))))

private def part3_454 : Tree :=
  (ask 58 (ask 93 (leaf 7) (leaf 5)) (leaf 5))

private def part3_455 : Tree :=
  (ask 45 (ask 31 (leaf 7) (ask 66 (leaf 7) (leaf 5))) (ask 60 (leaf 7) (ask 6 (leaf 5) (leaf 3))))

private def part3_456 : Tree :=
  (ask 10 (ask 45 (leaf 7) (leaf 5)) (leaf 5))

private def part3_457 : Tree :=
  (ask 17 (ask 60 (ask 53 (leaf 7) (leaf 5)) (ask 6 (leaf 5) (leaf 3))) (leaf 7))

private def part3_458 : Tree :=
  (ask 60 (ask 102 (leaf 7) (leaf 3)) (leaf 3))

private def part3_459 : Tree :=
  (ask 17 (ask 10 (ask 31 (leaf 7) (ask 66 (leaf 7) (leaf 5))) (ask 45 (leaf 7) (leaf 5))) (ask 137 (leaf 7) (ask 5 (leaf 5) (leaf 3))))

private def part3_460 : Tree :=
  (ask 123 (leaf 7) (ask 17 (ask 6 (leaf 5) (leaf 3)) (leaf 7)))

private def part3_461 : Tree :=
  (ask 137 (leaf 7) (ask 30 (ask 26 (leaf 5) (leaf 3)) (leaf 7)))

private def part3_462 : Tree :=
  (ask 74 (ask 95 (leaf 7) (leaf 3)) (leaf 3))

private def part3_463 : Tree :=
  (ask 74 (ask 67 (leaf 7) (leaf 5)) (ask 10 (leaf 3) (leaf 2)))

private def part3_464 : Tree :=
  (ask 2 (ask 30 (ask 23 (ask 51 part3_451 part3_452) (ask 123 part3_453 part3_454)) (ask 3 (ask 95 part3_455 part3_456) (ask 81 part3_457 part3_458))) (ask 32 (ask 79 (ask 3 part3_459 part3_460) (leaf 7)) (ask 102 (ask 53 part3_461 part3_462) (ask 44 (leaf 5) part3_463))))

private def part3_465 : Tree :=
  (ask 53 (ask 95 (leaf 7) (ask 200 (leaf 7) (leaf 5))) (ask 88 (leaf 7) (leaf 5)))

private def part3_466 : Tree :=
  (ask 81 (leaf 7) (leaf 5))

private def part3_467 : Tree :=
  (ask 60 (ask 165 (ask 32 (ask 46 part3_465 part3_466) (ask 137 (leaf 7) part3_203)) (ask 95 (ask 200 (leaf 7) (leaf 5)) (leaf 5))) (ask 95 (ask 200 (ask 165 (leaf 7) part3_148) (leaf 5)) (leaf 5)))

private def part3_468 : Tree :=
  (ask 25 (ask 46 (ask 53 (leaf 7) (ask 88 (leaf 7) (leaf 5))) (ask 116 (leaf 7) (leaf 5))) (ask 60 (leaf 7) (leaf 5)))

private def part3_469 : Tree :=
  (ask 137 (leaf 7) (ask 5 (leaf 5) (leaf 3)))

private def part3_470 : Tree :=
  (ask 116 (leaf 7) (leaf 5))

private def part3_471 : Tree :=
  (ask 116 (ask 25 (leaf 7) (leaf 5)) (ask 8 (leaf 5) (leaf 3)))

private def part3_472 : Tree :=
  (ask 74 (ask 95 (ask 186 (ask 32 part3_468 part3_469) (ask 46 part3_470 (leaf 5))) (ask 60 (ask 32 part3_471 (leaf 3)) (ask 14 (leaf 5) part3_111))) (ask 32 (ask 53 (ask 95 part3_368 part3_338) (leaf 3)) (leaf 3)))

private def part3_473 : Tree :=
  (ask 151 (ask 186 (ask 32 (ask 95 part3_368 part3_228) (leaf 3)) (ask 1 (ask 16 (leaf 3) part3_111) (ask 9 (leaf 5) part3_148))) (ask 16 (ask 29 (leaf 5) (ask 17 (leaf 5) part3_186)) (leaf 5)))

private def part3_474 : Tree :=
  (ask 25 (ask 88 (leaf 7) (ask 123 (leaf 7) (leaf 5))) (ask 95 (leaf 7) (leaf 5)))

private def part3_475 : Tree :=
  (ask 186 (leaf 7) (ask 3 (leaf 5) (leaf 3)))

private def part3_476 : Tree :=
  (ask 25 (ask 88 (leaf 7) (leaf 5)) (leaf 5))

private def part3_477 : Tree :=
  (ask 12 (leaf 5) (leaf 3))

private def part3_478 : Tree :=
  (ask 10 (leaf 3) (leaf 2))

private def part3_479 : Tree :=
  (ask 60 (ask 11 (ask 158 (ask 81 part3_474 part3_475) (ask 88 part3_367 (leaf 5))) (ask 81 (ask 116 part3_115 part3_203) (leaf 5))) (ask 200 (ask 144 (ask 81 part3_476 part3_477) (leaf 3)) (ask 12 (leaf 5) (ask 42 (leaf 5) part3_478))))

private def part3_480 : Tree :=
  (ask 48 (leaf 5) (ask 2 (leaf 3) (leaf 2)))

private def part3_481 : Tree :=
  (ask 81 (ask 123 (ask 116 (ask 60 part3_372 part3_480) (leaf 2)) (ask 28 (leaf 3) (ask 6 (leaf 5) part3_301))) (ask 16 (leaf 3) (ask 46 (leaf 3) (ask 24 (leaf 5) part3_301))))

private def part3_482 : Tree :=
  (ask 30 (ask 63 (leaf 7) (leaf 5)) (ask 6 (leaf 5) (leaf 3)))

private def part3_483 : Tree :=
  (ask 60 (leaf 7) (leaf 3))

private def part3_484 : Tree :=
  (ask 14 (ask 9 (ask 58 (ask 11 part3_482 part3_111) (leaf 5)) (ask 102 (ask 98 part3_483 part3_111) (leaf 3))) (ask 13 (leaf 3) (ask 2 (ask 9 (leaf 5) (leaf 3)) (leaf 3))))

private def part3_485 : Tree :=
  (ask 9 (leaf 5) (leaf 3))

private def part3_486 : Tree :=
  (ask 193 (ask 119 (ask 24 (leaf 5) (ask 12 (leaf 5) part3_478)) (ask 32 (ask 123 (leaf 7) part3_485) (leaf 3))) (ask 13 (ask 9 (leaf 5) (ask 12 (leaf 5) (leaf 3))) (leaf 5)))

private def part3_487 : Tree :=
  (ask 10 (ask 31 (leaf 7) (ask 66 (leaf 7) (leaf 5))) (ask 45 (leaf 7) (leaf 5)))

private def part3_488 : Tree :=
  (ask 74 (leaf 7) (ask 5 (leaf 5) (leaf 3)))

private def part3_489 : Tree :=
  (ask 59 (ask 6 (leaf 5) (leaf 3)) (leaf 7))

private def part3_490 : Tree :=
  (ask 25 (leaf 7) (leaf 5))

private def part3_491 : Tree :=
  (ask 60 (ask 109 (ask 3 (ask 59 part3_487 part3_488) (ask 123 (leaf 7) part3_489)) (ask 74 (ask 179 (leaf 7) part3_92) (leaf 5))) (ask 95 (ask 81 (ask 144 part3_490 part3_148) (leaf 3)) (ask 12 (leaf 5) (ask 3 (leaf 5) (leaf 3)))))

private def part3_492 : Tree :=
  (ask 151 (ask 53 (ask 60 (ask 74 part3_368 part3_203) (ask 3 (leaf 5) (leaf 3))) (ask 1 (leaf 3) (ask 13 (leaf 3) (leaf 2)))) (ask 37 (ask 17 (leaf 5) (ask 23 (leaf 5) part3_186)) (ask 3 (ask 17 (leaf 5) (leaf 2)) (leaf 2))))

private def part3_493 : Tree :=
  (ask 53 (ask 60 (ask 81 (ask 74 part3_115 (leaf 5)) (ask 15 (leaf 5) (leaf 3))) (ask 12 (ask 27 (leaf 5) (leaf 3)) (leaf 3))) (ask 13 (ask 28 (leaf 3) (ask 2 (leaf 5) (leaf 3))) (ask 2 (leaf 5) (ask 17 (leaf 5) (leaf 3)))))

private def part3_494 : Tree :=
  (ask 13 (leaf 3) (ask 43 (leaf 3) (ask 27 (leaf 5) (ask 1 (leaf 3) (leaf 2)))))

private def part3_495 : Tree :=
  (ask 24 (ask 17 (ask 45 (ask 31 (leaf 7) (leaf 5)) (ask 9 (leaf 5) (leaf 3))) (ask 14 (leaf 5) (leaf 3))) (ask 18 (ask 33 (leaf 5) (leaf 3)) (leaf 3)))

private def part3_496 : Tree :=
  (ask 10 (leaf 3) (ask 16 (leaf 3) (ask 22 (leaf 3) (leaf 2))))

private def part3_497 : Tree :=
  (ask 24 (leaf 5) (leaf 7))

private def part3_498 : Tree :=
  (ask 178 (ask 1 (leaf 3) (ask 13 (leaf 3) (ask 19 (leaf 3) (leaf 2)))) (ask 10 (ask 15 (ask 30 (leaf 5) (leaf 3)) (leaf 3)) (ask 17 (ask 12 (leaf 5) (leaf 3)) (ask 31 part3_184 part3_497))))

private def part3_499 : Tree :=
  (ask 39 (ask 18 (ask 11 (ask 25 part3_464 part3_467) (ask 81 part3_472 part3_473)) (ask 53 (ask 102 part3_479 part3_481) (ask 28 part3_484 part3_486))) (ask 102 (ask 18 (ask 11 part3_491 part3_492) (ask 207 part3_493 part3_494)) (ask 3 (ask 108 part3_495 part3_496) (ask 73 (leaf 3) part3_498))))

private def part3_500 : Tree :=
  (ask 67 (leaf 7) (leaf 5))

private def part3_501 : Tree :=
  (ask 95 (ask 2 (ask 9 (ask 16 part3_202 part3_122) (ask 39 (leaf 7) part3_148)) (ask 32 (leaf 7) (ask 74 part3_500 part3_243))) (ask 60 (ask 11 (ask 200 (leaf 7) part3_111) (leaf 3)) (ask 10 (ask 2 (leaf 5) (leaf 3)) (leaf 5))))

private def part3_502 : Tree :=
  (ask 8 (leaf 3) (leaf 2))

private def part3_503 : Tree :=
  (ask 88 (ask 39 (ask 60 (ask 53 (leaf 7) part3_111) (ask 6 (leaf 5) part3_478)) (leaf 3)) (ask 23 (ask 2 (ask 6 (leaf 5) part3_502) (leaf 2)) (ask 13 (ask 2 (leaf 5) part3_478) (leaf 5))))

private def part3_504 : Tree :=
  (ask 60 (leaf 7) (leaf 5))

private def part3_505 : Tree :=
  (ask 81 (ask 74 (ask 18 (ask 11 part3_504 (leaf 5)) (ask 2 (leaf 5) (leaf 2))) (leaf 2)) (ask 12 (leaf 5) (ask 24 (leaf 5) (ask 2 (leaf 3) (leaf 2)))))

private def part3_506 : Tree :=
  (ask 34 (ask 64 (ask 14 (leaf 5) (ask 10 (leaf 3) (leaf 2))) (leaf 2)) (leaf 2))

private def part3_507 : Tree :=
  (ask 80 (ask 87 (ask 3 (ask 31 part3_163 (leaf 5)) (ask 9 (leaf 5) (leaf 3))) (leaf 3)) (ask 40 (ask 55 (leaf 3) (ask 2 (leaf 5) (leaf 3))) (ask 9 (leaf 5) (ask 12 (leaf 5) (leaf 3)))))

private def part3_508 : Tree :=
  (ask 40 (leaf 3) (ask 70 (leaf 3) (ask 12 (leaf 5) (ask 16 (leaf 3) (leaf 2)))))

private def part3_509 : Tree :=
  (ask 16 (leaf 3) (leaf 2))

private def part3_510 : Tree :=
  (ask 55 (ask 22 (ask 12 (leaf 5) (ask 24 (leaf 5) part3_509)) (ask 2 (ask 14 (leaf 5) (leaf 2)) (leaf 2))) (ask 5 (ask 2 (leaf 5) (ask 12 (leaf 5) (leaf 2))) (leaf 5)))

private def part3_511 : Tree :=
  (ask 59 (ask 9 (ask 24 (leaf 5) (ask 54 (leaf 5) part3_301)) (ask 24 (ask 39 (leaf 5) (leaf 3)) (leaf 3))) (ask 31 (ask 6 (ask 21 (leaf 5) (leaf 3)) (leaf 3)) (ask 52 (ask 12 (leaf 5) (leaf 3)) (ask 3 (leaf 5) part3_497))))

private def part3_512 : Tree :=
  (ask 80 (leaf 7) (leaf 5))

private def part3_513 : Tree :=
  (ask 10 (ask 45 (ask 38 (ask 31 part3_512 (leaf 5)) (ask 2 (leaf 5) (leaf 3))) (ask 9 (leaf 5) (ask 39 (leaf 5) (leaf 3)))) (ask 5 (ask 2 (leaf 5) (ask 12 (leaf 5) (leaf 2))) (leaf 5)))

private def part3_514 : Tree :=
  (ask 12 (ask 2 (leaf 5) (ask 22 (leaf 5) (ask 32 (leaf 5) (leaf 2)))) (ask 22 (ask 42 (leaf 5) (ask 72 (leaf 5) part3_478)) (ask 2 (ask 32 (leaf 5) (leaf 2)) (leaf 2))))

private def part3_515 : Tree :=
  (ask 59 (leaf 5) (leaf 7))

private def part3_516 : Tree :=
  (ask 17 (ask 27 (ask 12 (leaf 5) (ask 42 (leaf 5) part3_301)) (ask 12 (ask 42 (leaf 5) (leaf 3)) (leaf 3))) (ask 31 (ask 6 (ask 21 (leaf 5) (leaf 3)) (leaf 3)) (ask 52 (ask 12 (leaf 5) (leaf 3)) (ask 3 (leaf 5) part3_515))))

private def part3_517 : Tree :=
  (ask 19 (leaf 5) (ask 49 (leaf 5) (ask 79 (leaf 5) (ask 5 (leaf 3) (leaf 2)))))

private def part3_518 : Tree :=
  (ask 39 (leaf 5) (leaf 7))

private def part3_519 : Tree :=
  (ask 179 (ask 9 (ask 19 (leaf 5) (ask 34 (leaf 5) (leaf 3))) (ask 24 (ask 39 (leaf 5) (leaf 3)) (leaf 3))) (ask 11 (ask 6 (leaf 5) (leaf 3)) (ask 18 (leaf 5) (ask 32 (leaf 5) part3_518))))

private def part3_520 : Tree :=
  (ask 116 (ask 1 (leaf 5) (ask 16 (leaf 5) (leaf 3))) (ask 39 (ask 14 (leaf 5) (leaf 2)) (ask 18 (leaf 5) (ask 32 (leaf 5) part3_388))))

private def part3_521 : Tree :=
  (ask 88 (leaf 5) (leaf 7))

private def part3_522 : Tree :=
  (ask 144 (leaf 5) (leaf 7))

private def part3_523 : Tree :=
  (ask 137 (leaf 5) (leaf 7))

private def part3_524 : Tree :=
  (ask 46 (ask 15 (leaf 7) (leaf 5)) (leaf 7))

private def part3_525 : Tree :=
  (ask 8 (ask 53 (leaf 5) (leaf 7)) (ask 39 (ask 144 (leaf 5) (leaf 7)) (ask 102 (ask 137 (leaf 5) (leaf 7)) (leaf 7))))

private def part3_526 : Tree :=
  (ask 18 (ask 53 (leaf 5) (ask 39 (ask 14 (leaf 5) (leaf 3)) (ask 32 (leaf 5) part3_521))) (ask 109 (ask 39 (leaf 5) (ask 172 part3_477 part3_522)) (ask 32 (ask 102 (leaf 5) part3_523) (ask 1 part3_524 part3_525))))

private def part3_527 : Tree :=
  (ask 25 (ask 165 (ask 46 (ask 18 part3_501 part3_503) (ask 32 part3_505 part3_506)) (ask 10 (ask 24 part3_507 part3_508) (ask 87 part3_510 part3_511))) (ask 67 (ask 24 (ask 115 part3_513 (leaf 5)) (ask 87 part3_514 part3_516)) (ask 74 (ask 144 part3_517 part3_519) (ask 11 part3_520 part3_526))))

private def part3_528 : Tree :=
  (ask 8 (ask 15 (ask 29 (leaf 7) (ask 64 (leaf 7) (leaf 5))) (ask 50 (leaf 7) (leaf 5))) (ask 68 (leaf 7) (leaf 5)))

private def part3_529 : Tree :=
  (ask 61 (leaf 7) (ask 96 (leaf 7) (leaf 5)))

private def part3_530 : Tree :=
  (ask 19 (ask 33 (ask 26 (ask 1 part3_528 part3_529) (ask 61 part3_44 (leaf 5))) (ask 68 (ask 96 part3_190 part3_485) (leaf 5))) (ask 159 (ask 61 (ask 33 part3_26 (leaf 5)) (ask 10 (leaf 5) (leaf 3))) (leaf 5)))

private def part3_531 : Tree :=
  (ask 110 (leaf 7) (leaf 5))

private def part3_532 : Tree :=
  (ask 75 (ask 26 (ask 19 (ask 33 part3_531 (leaf 5)) (leaf 5)) (ask 2 (leaf 5) (leaf 3))) (ask 17 (leaf 5) (ask 27 (leaf 5) (leaf 2))))

private def part3_533 : Tree :=
  (ask 26 (leaf 7) (leaf 5))

private def part3_534 : Tree :=
  (ask 159 (ask 33 (ask 5 (ask 19 part3_533 (leaf 5)) (leaf 5)) (ask 27 (leaf 5) (leaf 3))) (ask 27 (ask 42 (leaf 5) (ask 57 (leaf 5) (leaf 3))) (ask 42 (ask 57 (leaf 5) (leaf 3)) (leaf 3))))

private def part3_535 : Tree :=
  (ask 42 (leaf 5) (ask 72 (leaf 5) (ask 102 (leaf 5) (ask 2 (leaf 3) (leaf 2)))))

private def part3_536 : Tree :=
  (ask 120 (ask 1 (ask 43 (ask 15 part3_260 (leaf 5)) (ask 16 (leaf 5) (leaf 3))) (ask 22 (ask 37 (leaf 5) (leaf 3)) (leaf 3))) (ask 20 (ask 5 (leaf 3) (ask 22 (leaf 5) (leaf 3))) (ask 22 (leaf 5) (ask 52 (leaf 5) part3_301))))

private def part3_537 : Tree :=
  (ask 22 (ask 2 (leaf 5) (ask 42 (leaf 5) (ask 52 (leaf 5) (leaf 2)))) (ask 2 (ask 52 (leaf 5) (ask 82 (leaf 5) part3_502)) (ask 42 (ask 52 (leaf 5) (leaf 2)) (leaf 2))))

private def part3_538 : Tree :=
  (ask 92 (leaf 5) (leaf 7))

private def part3_539 : Tree :=
  (ask 127 (ask 2 (leaf 5) (ask 42 (leaf 5) (ask 52 (leaf 5) (leaf 2)))) (ask 57 (ask 37 (leaf 5) (ask 52 (leaf 5) (leaf 3))) (ask 8 (ask 13 (leaf 5) (leaf 3)) (ask 1 (leaf 5) part3_538))))

private def part3_540 : Tree :=
  (ask 23 (leaf 7) (leaf 5))

private def part3_541 : Tree :=
  (ask 100 (ask 9 (ask 30 (ask 16 part3_540 (leaf 5)) (ask 24 (leaf 5) (leaf 3))) (ask 27 (ask 42 (leaf 5) (leaf 3)) (leaf 3))) (ask 20 (ask 5 (leaf 3) (ask 22 (leaf 5) (leaf 3))) (ask 22 (leaf 5) (ask 52 (leaf 5) part3_502))))

private def part3_542 : Tree :=
  (ask 42 (ask 22 (leaf 5) (ask 52 (leaf 5) (ask 62 (leaf 5) (leaf 2)))) (ask 62 (ask 72 (leaf 5) (ask 102 (leaf 5) part3_502)) (ask 22 (ask 52 (leaf 5) (leaf 2)) (leaf 2))))

private def part3_543 : Tree :=
  (ask 62 (ask 92 (ask 42 (leaf 5) (ask 8 (leaf 3) (leaf 2))) (leaf 2)) (leaf 2))

private def part3_544 : Tree :=
  (ask 142 (ask 42 (leaf 5) (ask 72 (leaf 5) (ask 10 (leaf 3) (leaf 2)))) (ask 135 (leaf 2) (ask 23 (ask 8 (leaf 5) (leaf 2)) (ask 16 (leaf 5) part3_269))))

private def part3_545 : Tree :=
  (ask 2 (leaf 3) (ask 8 (leaf 3) (ask 14 (leaf 3) (leaf 2))))

private def part3_546 : Tree :=
  (ask 89 (ask 2 (ask 8 (leaf 3) (ask 14 (leaf 3) (leaf 2))) (ask 8 (ask 14 (leaf 3) (leaf 2)) (leaf 2))) (ask 47 (ask 42 (leaf 5) (ask 2 (leaf 3) (leaf 2))) (ask 40 (ask 15 (leaf 5) (leaf 3)) (ask 26 (leaf 5) part3_398))))

private def part3_547 : Tree :=
  (ask 152 (leaf 5) (leaf 7))

private def part3_548 : Tree :=
  (ask 82 (ask 27 (ask 42 (leaf 5) (ask 57 (leaf 5) (leaf 3))) (ask 42 (ask 57 (leaf 5) (leaf 3)) (leaf 3))) (ask 89 (ask 2 (leaf 3) (ask 8 (leaf 3) (leaf 2))) (ask 26 (ask 6 (leaf 5) (leaf 3)) (ask 33 (leaf 5) part3_547))))

private def part3_549 : Tree :=
  (ask 15 (leaf 7) (ask 6 (leaf 5) (leaf 3)))

private def part3_550 : Tree :=
  (ask 68 (ask 3 (leaf 5) (leaf 3)) (leaf 7))

private def part3_551 : Tree :=
  (ask 19 (ask 54 (leaf 5) (leaf 7)) (ask 82 (ask 152 (leaf 5) (leaf 7)) (leaf 7)))

private def part3_552 : Tree :=
  (ask 61 (ask 26 (ask 6 (leaf 5) (ask 21 (leaf 5) (leaf 3))) (ask 40 (leaf 3) (ask 103 part3_148 part3_277))) (ask 33 (ask 68 (leaf 5) (ask 103 (leaf 5) (leaf 7))) (ask 1 (ask 166 part3_549 (leaf 7)) (ask 8 part3_550 part3_551))))

private def part3_553 : Tree :=
  (ask 12 (ask 40 (ask 54 (ask 5 part3_530 part3_532) (ask 124 part3_534 part3_535)) (ask 29 (ask 50 part3_536 part3_537) (ask 22 (leaf 5) part3_539))) (ask 117 (ask 2 (ask 44 part3_541 part3_542) (ask 65 part3_543 part3_544)) (ask 5 (ask 194 part3_545 part3_546) (ask 47 part3_548 part3_552))))

private def part3_554 : Tree :=
  (ask 59 (ask 94 (ask 38 (ask 66 (leaf 7) part3_148) (ask 2 (leaf 5) part3_509)) (leaf 2)) (ask 34 (leaf 3) (ask 2 (leaf 5) (ask 16 (leaf 3) (leaf 2)))))

private def part3_555 : Tree :=
  (ask 40 (ask 70 (ask 20 (leaf 5) (ask 16 (leaf 3) (leaf 2))) (leaf 2)) (leaf 2))

private def part3_556 : Tree :=
  (ask 45 (ask 6 (ask 12 (ask 18 (leaf 3) (leaf 2)) (leaf 2)) (leaf 2)) (ask 17 (ask 2 (ask 12 (leaf 5) (leaf 2)) (leaf 2)) (ask 31 (ask 26 (leaf 5) part3_509) (ask 3 (leaf 5) part3_497))))

private def part3_557 : Tree :=
  (ask 45 (ask 130 (ask 34 (leaf 3) (ask 20 (leaf 5) part3_509)) (ask 52 (ask 24 (leaf 7) part3_509) (leaf 2))) (ask 16 (leaf 3) (ask 22 (leaf 3) (ask 28 (leaf 3) (leaf 2)))))

private def part3_558 : Tree :=
  (ask 6 (leaf 5) (ask 16 (leaf 3) (leaf 2)))

private def part3_559 : Tree :=
  (ask 3 (leaf 5) (leaf 7))

private def part3_560 : Tree :=
  (ask 45 (ask 16 (ask 22 (ask 28 (leaf 3) (leaf 2)) (leaf 2)) (leaf 2)) (ask 52 (ask 40 (leaf 3) (ask 12 (leaf 5) part3_509)) (ask 165 (leaf 2) (ask 31 part3_558 part3_559))))

private def part3_561 : Tree :=
  (ask 102 (leaf 5) (leaf 7))

private def part3_562 : Tree :=
  (ask 172 (ask 34 (ask 12 (ask 2 (leaf 5) (leaf 3)) (leaf 3)) (ask 12 (leaf 5) (ask 42 (leaf 5) part3_478))) (ask 81 (ask 6 (ask 16 (leaf 5) (leaf 2)) (leaf 2)) (ask 193 (ask 18 (leaf 5) part3_478) (ask 60 (leaf 5) part3_561))))

private def part3_563 : Tree :=
  (ask 15 (leaf 5) (leaf 3))

private def part3_564 : Tree :=
  (ask 130 (leaf 5) (leaf 7))

private def part3_565 : Tree :=
  (ask 46 (ask 29 (leaf 7) (leaf 5)) (leaf 7))

private def part3_566 : Tree :=
  (ask 8 (ask 18 (leaf 5) (leaf 7)) (ask 95 (ask 130 (leaf 5) (leaf 7)) (ask 102 (ask 137 (leaf 5) (leaf 7)) (leaf 7))))

private def part3_567 : Tree :=
  (ask 11 (ask 116 (ask 6 (leaf 5) (ask 21 (leaf 5) (leaf 3))) (ask 53 (ask 8 (leaf 5) (leaf 2)) (ask 46 (leaf 5) part3_351))) (ask 88 (ask 18 (leaf 5) (ask 130 part3_563 part3_384)) (ask 60 (ask 95 (leaf 5) part3_564) (ask 1 part3_565 part3_566))))

private def part3_568 : Tree :=
  (ask 12 (leaf 3) (leaf 2))

private def part3_569 : Tree :=
  (ask 16 (leaf 5) (leaf 2))

private def part3_570 : Tree :=
  (ask 46 (ask 16 (leaf 5) (ask 26 (leaf 5) (ask 36 (leaf 5) (leaf 2)))) (ask 186 (ask 16 (leaf 5) (ask 76 (leaf 5) part3_568)) (ask 76 (ask 20 (leaf 7) part3_569) (leaf 2))))

private def part3_571 : Tree :=
  (ask 8 (leaf 5) (leaf 2))

private def part3_572 : Tree :=
  (ask 27 (leaf 5) (ask 41 (leaf 5) (leaf 7)))

private def part3_573 : Tree :=
  (ask 55 (ask 16 (ask 26 (ask 36 (leaf 5) (leaf 2)) (leaf 2)) (leaf 2)) (ask 146 (ask 16 (leaf 5) (ask 46 (leaf 5) part3_301)) (ask 125 (leaf 2) (ask 13 part3_571 part3_572))))

private def part3_574 : Tree :=
  (ask 67 (leaf 5) (leaf 7))

private def part3_575 : Tree :=
  (ask 123 (ask 8 (ask 18 (leaf 5) (ask 48 (leaf 5) part3_301)) (ask 18 (ask 28 (leaf 5) (leaf 2)) (leaf 2))) (ask 95 (ask 2 (leaf 3) (ask 8 (leaf 3) (leaf 2))) (ask 116 (ask 6 (leaf 5) (leaf 3)) (ask 18 (leaf 5) part3_574))))

private def part3_576 : Tree :=
  (ask 19 (leaf 5) (leaf 3))

private def part3_577 : Tree :=
  (ask 102 (ask 137 (leaf 5) (leaf 7)) (ask 116 (ask 151 (leaf 5) (leaf 7)) (leaf 7)))

private def part3_578 : Tree :=
  (ask 67 (ask 102 (leaf 5) (ask 151 (ask 6 (leaf 5) part3_478) (ask 137 (leaf 5) (leaf 7)))) (ask 46 (ask 116 (leaf 5) (ask 151 (leaf 5) (leaf 7))) (ask 74 (ask 179 part3_576 (leaf 7)) (ask 18 part3_521 part3_577))))

private def part3_579 : Tree :=
  (ask 137 (ask 2 (leaf 5) (ask 12 (leaf 5) (ask 22 (leaf 5) (leaf 2)))) (ask 172 (ask 2 (leaf 5) (ask 17 (leaf 5) (leaf 3))) (ask 18 (ask 8 (leaf 5) (leaf 3)) (ask 207 (leaf 5) (leaf 7)))))

private def part3_580 : Tree :=
  (ask 15 (leaf 7) (leaf 3))

private def part3_581 : Tree :=
  (ask 50 (leaf 7) (ask 10 (leaf 3) (leaf 2)))

private def part3_582 : Tree :=
  (ask 46 (leaf 5) (ask 137 (leaf 5) (leaf 7)))

private def part3_583 : Tree :=
  (ask 48 (leaf 5) (ask 10 (leaf 3) (leaf 2)))

private def part3_584 : Tree :=
  (ask 207 (leaf 5) (leaf 7))

private def part3_585 : Tree :=
  (ask 39 (ask 74 (leaf 5) (leaf 7)) (ask 172 (ask 207 (leaf 5) (leaf 7)) (leaf 7)))

private def part3_586 : Tree :=
  (ask 1 (ask 190 (ask 46 (ask 8 part3_580 (leaf 3)) (ask 8 (leaf 7) part3_581)) (ask 109 (ask 10 part3_509 (leaf 2)) (ask 53 part3_571 part3_582))) (ask 43 (ask 18 (leaf 5) (ask 193 part3_583 part3_523)) (ask 137 (ask 172 (leaf 5) part3_584) (ask 18 part3_384 part3_585))))

private def part3_587 : Tree :=
  (ask 50 (leaf 7) (ask 26 (leaf 5) (leaf 3)))

private def part3_588 : Tree :=
  (ask 102 (ask 2 (leaf 5) (leaf 3)) (leaf 7))

private def part3_589 : Tree :=
  (ask 18 (ask 123 (leaf 5) (leaf 7)) (ask 39 (ask 74 (leaf 5) (leaf 7)) (leaf 7)))

private def part3_590 : Tree :=
  (ask 53 (ask 18 (leaf 5) (ask 123 (leaf 5) (ask 158 (leaf 5) (leaf 7)))) (ask 158 (ask 18 (leaf 5) (ask 123 (leaf 5) (leaf 7))) (ask 1 (ask 46 part3_587 (leaf 7)) (ask 57 part3_588 part3_589))))

private def part3_591 : Tree :=
  (ask 10 (leaf 7) (ask 115 (leaf 7) (ask 13 (leaf 5) (leaf 3))))

private def part3_592 : Tree :=
  (ask 10 (ask 31 (leaf 7) (leaf 3)) (leaf 3))

private def part3_593 : Tree :=
  (ask 18 (ask 8 (leaf 5) (leaf 3)) (ask 39 (leaf 2) (leaf 7)))

private def part3_594 : Tree :=
  (ask 193 (leaf 5) (ask 39 (leaf 3) (leaf 7)))

private def part3_595 : Tree :=
  (ask 39 (ask 74 (leaf 5) (leaf 7)) (ask 46 (ask 81 (leaf 5) (leaf 7)) (ask 102 (ask 137 (leaf 5) (leaf 7)) (leaf 7))))

private def part3_596 : Tree :=
  (ask 179 (ask 19 (leaf 5) (leaf 3)) (leaf 7))

private def part3_597 : Tree :=
  (ask 46 (ask 81 (leaf 5) (leaf 7)) (ask 102 (ask 137 (leaf 5) (leaf 7)) (leaf 7)))

private def part3_598 : Tree :=
  (ask 39 (leaf 5) (ask 109 (leaf 5) (leaf 7)))

private def part3_599 : Tree :=
  (ask 66 (ask 81 (ask 26 (leaf 5) (leaf 3)) (leaf 7)) (ask 39 (ask 109 (leaf 5) (leaf 7)) (leaf 7)))

private def part3_600 : Tree :=
  (ask 81 (ask 116 (leaf 5) (ask 151 (leaf 5) (leaf 7))) (ask 116 (ask 151 (leaf 5) (leaf 7)) (leaf 7)))

private def part3_601 : Tree :=
  (ask 116 (ask 151 (leaf 5) (leaf 7)) (leaf 7))

private def part3_602 : Tree :=
  (ask 102 (ask 137 (ask 172 (leaf 5) (leaf 7)) (leaf 7)) (leaf 7))

private def part3_603 : Tree :=
  (ask 18 (ask 53 (ask 123 (leaf 5) (leaf 7)) (leaf 7)) (ask 39 (ask 74 (ask 109 (leaf 5) (leaf 7)) (leaf 7)) (ask 60 (ask 95 part3_564 (leaf 7)) (ask 81 part3_601 part3_602))))

private def part3_604 : Tree :=
  (ask 3 (ask 123 (ask 150 (ask 73 part3_591 part3_592) (ask 158 (leaf 5) part3_593)) (ask 10 (leaf 7) (ask 18 part3_594 part3_595))) (ask 17 (ask 172 (ask 102 (leaf 5) part3_523) (ask 74 part3_596 part3_597)) (ask 24 (ask 74 part3_598 part3_599) (ask 46 part3_600 part3_603))))

private def part3_605 : Tree :=
  (ask 25 (ask 39 (ask 10 (ask 52 part3_554 part3_555) (ask 185 (leaf 2) part3_556)) (ask 109 (ask 10 part3_557 part3_560) (ask 67 part3_562 part3_567))) (ask 11 (ask 81 (ask 6 part3_570 part3_573) (ask 53 part3_575 part3_578)) (ask 67 (ask 102 part3_579 part3_586) (ask 88 part3_590 part3_604))))

private def part3_606 : Tree :=
  (ask 8 (ask 15 (ask 22 (leaf 7) (ask 57 (leaf 7) (leaf 5))) (ask 50 (leaf 7) (leaf 5))) (ask 68 (leaf 7) (leaf 5)))

private def part3_607 : Tree :=
  (ask 26 (leaf 7) (ask 96 (leaf 7) (leaf 5)))

private def part3_608 : Tree :=
  (ask 12 (ask 61 (ask 33 (ask 1 part3_606 part3_607) (ask 68 part3_190 (leaf 5))) (ask 26 (ask 103 part3_44 part3_394) (leaf 5))) (ask 187 (ask 33 (ask 26 part3_189 (leaf 5)) (ask 15 (leaf 5) (leaf 3))) (leaf 5)))

private def part3_609 : Tree :=
  (ask 40 (leaf 7) (leaf 5))

private def part3_610 : Tree :=
  (ask 145 (ask 26 (ask 12 (ask 33 part3_609 (leaf 5)) (leaf 5)) (ask 29 (leaf 5) (leaf 3))) (ask 9 (leaf 5) (ask 29 (leaf 5) (leaf 2))))

private def part3_611 : Tree :=
  (ask 187 (ask 40 (ask 26 (ask 33 part3_189 (leaf 5)) (leaf 5)) (ask 4 (leaf 5) (leaf 3))) (ask 4 (ask 34 (leaf 5) (ask 49 (leaf 5) (leaf 3))) (ask 34 (ask 49 (leaf 5) (leaf 3)) (leaf 3))))

private def part3_612 : Tree :=
  (ask 4 (leaf 5) (ask 34 (leaf 5) (ask 64 (leaf 5) (ask 2 (leaf 3) (leaf 2)))))

private def part3_613 : Tree :=
  (ask 37 (leaf 7) (leaf 5))

private def part3_614 : Tree :=
  (ask 205 (ask 30 (ask 51 (ask 23 part3_613 (leaf 5)) (ask 15 (leaf 5) (leaf 3))) (ask 9 (ask 24 (leaf 5) (leaf 3)) (leaf 3))) (ask 5 (ask 20 (leaf 3) (ask 4 (leaf 5) (leaf 3))) (ask 9 (leaf 5) (ask 39 (leaf 5) part3_395))))

private def part3_615 : Tree :=
  (ask 9 (ask 29 (leaf 5) (ask 39 (leaf 5) (ask 49 (leaf 5) (leaf 2)))) (ask 29 (ask 39 (leaf 5) (ask 69 (leaf 5) part3_172)) (ask 39 (ask 49 (leaf 5) (leaf 2)) (leaf 2))))

private def part3_616 : Tree :=
  (ask 79 (leaf 5) (leaf 7))

private def part3_617 : Tree :=
  (ask 114 (ask 29 (leaf 5) (ask 39 (leaf 5) (ask 49 (leaf 5) (leaf 2)))) (ask 44 (ask 24 (leaf 5) (ask 39 (leaf 5) (leaf 3))) (ask 16 (ask 6 (leaf 5) (leaf 3)) (ask 23 (leaf 5) part3_616))))

private def part3_618 : Tree :=
  (ask 15 (leaf 7) (leaf 5))

private def part3_619 : Tree :=
  (ask 57 (ask 1 (ask 22 (ask 8 part3_618 (leaf 5)) (ask 16 (leaf 5) (leaf 3))) (ask 4 (ask 34 (leaf 5) (leaf 3)) (leaf 3))) (ask 17 (ask 2 (leaf 3) (ask 4 (leaf 5) (leaf 3))) (ask 9 (leaf 5) (ask 39 (leaf 5) part3_172))))

private def part3_620 : Tree :=
  (ask 49 (ask 9 (leaf 5) (ask 39 (leaf 5) (ask 59 (leaf 5) (leaf 2)))) (ask 59 (ask 79 (leaf 5) (ask 109 (leaf 5) part3_172)) (ask 9 (ask 39 (leaf 5) (leaf 2)) (leaf 2))))

private def part3_621 : Tree :=
  (ask 59 (ask 89 (ask 49 (leaf 5) (ask 5 (leaf 3) (leaf 2))) (leaf 2)) (leaf 2))

private def part3_622 : Tree :=
  (ask 64 (leaf 5) (leaf 7))

private def part3_623 : Tree :=
  (ask 99 (ask 49 (leaf 5) (ask 79 (leaf 5) (ask 3 (leaf 3) (leaf 2)))) (ask 120 (leaf 2) (ask 8 (ask 3 (leaf 5) (leaf 2)) (ask 1 (leaf 5) part3_622))))

private def part3_624 : Tree :=
  (ask 5 (leaf 3) (ask 11 (leaf 3) (ask 17 (leaf 3) (leaf 2))))

private def part3_625 : Tree :=
  (ask 152 (ask 5 (ask 11 (leaf 3) (ask 17 (leaf 3) (leaf 2))) (ask 11 (ask 17 (leaf 3) (leaf 2)) (leaf 2))) (ask 26 (ask 1 (leaf 5) (ask 5 (leaf 3) (leaf 2))) (ask 33 (ask 13 (leaf 5) (leaf 3)) (ask 5 (leaf 5) part3_357))))

private def part3_626 : Tree :=
  (ask 201 (ask 1 (ask 16 (leaf 5) (ask 31 (leaf 5) (leaf 3))) (ask 16 (ask 31 (leaf 5) (leaf 3)) (leaf 3))) (ask 152 (ask 5 (leaf 3) (ask 11 (leaf 3) (leaf 2))) (ask 68 (ask 13 (leaf 5) (leaf 3)) (ask 54 (leaf 5) part3_355))))

private def part3_627 : Tree :=
  (ask 68 (ask 103 (leaf 5) (leaf 7)) (ask 89 (ask 159 (leaf 5) (leaf 7)) (leaf 7)))

private def part3_628 : Tree :=
  (ask 33 (ask 68 (ask 13 (leaf 5) (ask 28 (leaf 5) (leaf 3))) (ask 75 (leaf 3) (ask 54 part3_18 part3_278))) (ask 54 (ask 89 (leaf 5) (ask 159 part3_18 (leaf 7))) (ask 47 (ask 152 part3_141 (leaf 7)) (ask 61 part3_277 part3_627))))

private def part3_629 : Tree :=
  (ask 19 (ask 75 (ask 82 (ask 5 part3_608 part3_610) (ask 12 part3_611 part3_612)) (ask 2 (ask 65 part3_614 part3_615) (ask 9 (leaf 5) part3_617))) (ask 124 (ask 29 (ask 155 part3_619 part3_620) (ask 50 part3_621 part3_623)) (ask 110 (ask 47 part3_624 part3_625) (ask 26 part3_626 part3_628))))

private def part3_630 : Tree :=
  (ask 15 (ask 22 (ask 78 (ask 29 (leaf 7) (leaf 5)) (ask 12 (leaf 5) (leaf 3))) (ask 10 (leaf 5) (ask 2 (leaf 3) (leaf 2)))) (ask 6 (ask 21 (leaf 5) (leaf 3)) (leaf 3)))

private def part3_631 : Tree :=
  (ask 22 (leaf 5) (leaf 7))

private def part3_632 : Tree :=
  (ask 176 (ask 5 (leaf 3) (ask 11 (leaf 3) (ask 17 (leaf 3) (leaf 2)))) (ask 8 (ask 3 (ask 13 (leaf 5) (leaf 3)) (leaf 3)) (ask 29 (ask 4 (leaf 5) (leaf 3)) (ask 15 (leaf 5) part3_631))))

private def part3_633 : Tree :=
  (ask 2 (leaf 3) (ask 32 (leaf 3) (ask 6 (leaf 5) (ask 8 (leaf 3) (leaf 2)))))

private def part3_634 : Tree :=
  (ask 70 (leaf 5) (leaf 7))

private def part3_635 : Tree :=
  (ask 161 (ask 6 (ask 1 (leaf 5) (ask 16 (leaf 5) (leaf 3))) (ask 21 (ask 36 (leaf 5) (leaf 3)) (leaf 3))) (ask 98 (ask 3 (leaf 5) (leaf 3)) (ask 21 (leaf 5) (ask 49 (leaf 5) part3_634))))

private def part3_636 : Tree :=
  (ask 189 (ask 44 (ask 4 (leaf 5) (ask 34 (leaf 5) part3_301)) (ask 4 (ask 24 (leaf 5) (leaf 2)) (leaf 2))) (ask 77 (ask 2 (leaf 3) (ask 8 (leaf 3) (leaf 2))) (ask 98 (ask 3 (leaf 5) (leaf 3)) (ask 49 (leaf 5) part3_634))))

private def part3_637 : Tree :=
  (ask 91 (leaf 5) (leaf 7))

private def part3_638 : Tree :=
  (ask 49 (ask 154 (leaf 5) (leaf 7)) (ask 105 (ask 140 (leaf 5) (leaf 7)) (leaf 7)))

private def part3_639 : Tree :=
  (ask 133 (ask 168 (leaf 5) (ask 175 (ask 30 (leaf 5) part3_263) (ask 28 (leaf 5) (leaf 7)))) (ask 70 (ask 105 (leaf 5) (ask 140 (leaf 5) (leaf 7))) (ask 98 (ask 203 part3_307 (leaf 7)) (ask 21 part3_637 part3_638))))

private def part3_640 : Tree :=
  (ask 21 (ask 1 (leaf 5) (ask 11 (leaf 5) (ask 31 (leaf 5) (leaf 2)))) (ask 11 (ask 51 (leaf 5) (ask 81 (leaf 5) part3_172)) (ask 1 (ask 31 (leaf 5) (leaf 2)) (leaf 2))))

private def part3_641 : Tree :=
  (ask 49 (leaf 5) (leaf 7))

private def part3_642 : Tree :=
  (ask 91 (ask 6 (ask 21 (leaf 5) (ask 36 (leaf 5) (leaf 3))) (ask 21 (ask 36 (leaf 5) (leaf 3)) (leaf 3))) (ask 140 (ask 5 (leaf 3) (ask 11 (leaf 3) (leaf 2))) (ask 98 (ask 3 (leaf 5) (leaf 3)) (ask 21 (leaf 5) part3_641))))

private def part3_643 : Tree :=
  (ask 140 (ask 5 (leaf 3) (ask 11 (leaf 3) (ask 17 (leaf 3) (leaf 2)))) (ask 77 (ask 12 (ask 22 (leaf 5) (leaf 3)) (leaf 3)) (ask 98 (ask 3 (leaf 5) (leaf 3)) (ask 21 (leaf 5) part3_641))))

private def part3_644 : Tree :=
  (ask 21 (leaf 5) (ask 63 (leaf 5) (leaf 7)))

private def part3_645 : Tree :=
  (ask 154 (leaf 5) (leaf 7))

private def part3_646 : Tree :=
  (ask 126 (leaf 5) (leaf 7))

private def part3_647 : Tree :=
  (ask 63 (leaf 5) (leaf 7))

private def part3_648 : Tree :=
  (ask 49 (ask 154 (leaf 5) (leaf 7)) (ask 91 (ask 126 (leaf 5) (leaf 7)) (leaf 7)))

private def part3_649 : Tree :=
  (ask 98 (ask 28 (ask 3 (leaf 5) (ask 18 (leaf 5) (leaf 3))) (ask 77 (leaf 3) (ask 119 part3_18 part3_644))) (ask 119 (ask 49 (leaf 5) (ask 161 part3_337 part3_645)) (ask 21 (ask 91 (leaf 5) part3_646) (ask 28 part3_647 part3_648))))

private def part3_650 : Tree :=
  (ask 98 (leaf 5) (ask 203 (leaf 5) (ask 49 (ask 29 (leaf 5) (leaf 3)) (ask 133 (leaf 5) (leaf 7)))))

private def part3_651 : Tree :=
  (ask 3 (leaf 5) (leaf 2))

private def part3_652 : Tree :=
  (ask 98 (ask 3 (leaf 5) (leaf 3)) (leaf 7))

private def part3_653 : Tree :=
  (ask 42 (ask 77 (leaf 5) (leaf 7)) (ask 119 (ask 154 (leaf 5) (leaf 7)) (leaf 7)))

private def part3_654 : Tree :=
  (ask 49 (ask 119 (ask 9 (leaf 5) (ask 24 (leaf 5) (leaf 3))) (ask 70 (leaf 3) (ask 133 part3_148 part3_645))) (ask 168 (ask 133 (leaf 5) (ask 98 part3_651 (leaf 7))) (ask 1 (ask 91 part3_549 (leaf 7)) (ask 8 part3_652 part3_653))))

private def part3_655 : Tree :=
  (ask 19 (leaf 5) (leaf 7))

private def part3_656 : Tree :=
  (ask 5 (leaf 7) (ask 19 (leaf 5) (leaf 7)))

private def part3_657 : Tree :=
  (ask 63 (ask 98 (leaf 5) (leaf 7)) (ask 119 (ask 1 (leaf 7) (ask 29 (leaf 5) (leaf 7))) (leaf 7)))

private def part3_658 : Tree :=
  (ask 189 (ask 49 (leaf 5) (ask 119 (leaf 5) (ask 5 (leaf 7) part3_655))) (ask 49 (ask 119 (leaf 5) (ask 70 (leaf 3) part3_656)) (ask 77 (ask 182 part3_477 (leaf 7)) (ask 21 part3_637 part3_657))))

private def part3_659 : Tree :=
  (ask 4 (leaf 7) (ask 109 (leaf 7) (ask 1 (leaf 5) (leaf 3))))

private def part3_660 : Tree :=
  (ask 4 (ask 25 (leaf 7) (leaf 3)) (leaf 3))

private def part3_661 : Tree :=
  (ask 91 (ask 6 (leaf 5) (leaf 2)) (ask 77 (leaf 3) (leaf 7)))

private def part3_662 : Tree :=
  (ask 182 (ask 22 (leaf 5) (leaf 3)) (leaf 7))

private def part3_663 : Tree :=
  (ask 21 (ask 91 (leaf 5) (leaf 7)) (ask 49 (ask 119 (leaf 5) (leaf 7)) (ask 63 (ask 98 (leaf 5) (leaf 7)) (leaf 7))))

private def part3_664 : Tree :=
  (ask 98 (leaf 5) (leaf 7))

private def part3_665 : Tree :=
  (ask 147 (ask 22 (leaf 5) (leaf 3)) (leaf 7))

private def part3_666 : Tree :=
  (ask 49 (ask 119 (leaf 5) (leaf 7)) (ask 63 (ask 98 (leaf 5) (leaf 7)) (leaf 7)))

private def part3_667 : Tree :=
  (ask 77 (leaf 5) (ask 112 (leaf 5) (leaf 7)))

private def part3_668 : Tree :=
  (ask 74 (ask 119 (ask 9 (leaf 5) (leaf 3)) (leaf 7)) (ask 77 (ask 112 (leaf 5) (leaf 7)) (leaf 7)))

private def part3_669 : Tree :=
  (ask 119 (ask 189 (leaf 5) (ask 4 (leaf 5) (leaf 7))) (ask 189 (ask 4 (leaf 5) (leaf 7)) (leaf 7)))

private def part3_670 : Tree :=
  (ask 133 (leaf 5) (leaf 7))

private def part3_671 : Tree :=
  (ask 105 (ask 140 (leaf 5) (leaf 7)) (leaf 7))

private def part3_672 : Tree :=
  (ask 119 (ask 189 (ask 4 (leaf 5) (leaf 7)) (leaf 7)) (leaf 7))

private def part3_673 : Tree :=
  (ask 21 (ask 91 (ask 126 (leaf 5) (leaf 7)) (leaf 7)) (ask 42 (ask 77 (ask 112 (leaf 5) (leaf 7)) (leaf 7)) (ask 63 (ask 98 part3_670 (leaf 7)) (ask 70 part3_671 part3_672))))

private def part3_674 : Tree :=
  (ask 11 (ask 161 (ask 200 (ask 46 part3_659 part3_660) (ask 196 (leaf 5) part3_661)) (ask 25 (leaf 7) (ask 77 part3_662 part3_663))) (ask 18 (ask 133 (ask 63 (leaf 5) part3_664) (ask 42 part3_665 part3_666)) (ask 32 (ask 42 part3_667 part3_668) (ask 49 part3_669 part3_673))))

private def part3_675 : Tree :=
  (ask 35 (ask 182 (ask 1 (ask 141 part3_630 (leaf 3)) (ask 71 (leaf 3) part3_632)) (ask 56 (ask 77 part3_633 part3_635) (ask 119 part3_636 part3_639))) (ask 56 (ask 196 (ask 126 part3_640 part3_642) (ask 182 part3_643 part3_649)) (ask 28 (ask 63 part3_650 part3_654) (ask 154 part3_658 part3_674))))

private def part3_676 : Tree :=
  (ask 30 (leaf 7) (leaf 5))

private def part3_677 : Tree :=
  (ask 135 (ask 37 (ask 9 (ask 23 part3_676 (leaf 5)) (leaf 5)) (ask 1 (leaf 5) (leaf 3))) (ask 51 (leaf 5) (ask 81 (leaf 5) (ask 5 (leaf 3) (leaf 2)))))

private def part3_678 : Tree :=
  (ask 191 (ask 6 (leaf 5) (ask 16 (leaf 5) (ask 26 (leaf 5) (leaf 2)))) (ask 16 (ask 11 (leaf 5) (ask 26 (leaf 5) (leaf 3))) (ask 51 (ask 11 (leaf 5) (leaf 3)) (ask 23 (leaf 5) (leaf 7)))))

private def part3_679 : Tree :=
  (ask 16 (leaf 5) (ask 46 (leaf 5) (ask 76 (leaf 5) (ask 6 (leaf 3) (leaf 2)))))

private def part3_680 : Tree :=
  (ask 63 (ask 6 (ask 16 (leaf 5) (ask 8 (leaf 5) (leaf 2))) (ask 8 (ask 18 (leaf 5) (leaf 2)) (leaf 2))) (ask 161 (ask 6 (leaf 5) (ask 36 (leaf 5) part3_301)) (ask 2 (leaf 7) (ask 16 (leaf 5) (leaf 7)))))

private def part3_681 : Tree :=
  (ask 98 (ask 13 (ask 28 (leaf 5) (ask 43 (leaf 5) (leaf 3))) (ask 28 (ask 43 (leaf 5) (leaf 3)) (leaf 3))) (ask 42 (leaf 3) (ask 126 (ask 1 (leaf 5) (leaf 3)) (ask 133 part3_571 (leaf 7)))))

private def part3_682 : Tree :=
  (ask 5 (leaf 7) (ask 26 (leaf 5) (leaf 7)))

private def part3_683 : Tree :=
  (ask 35 (ask 70 (leaf 5) (leaf 7)) (ask 126 (ask 16 (leaf 5) (leaf 7)) (leaf 7)))

private def part3_684 : Tree :=
  (ask 161 (ask 126 (ask 1 (leaf 5) (ask 16 (leaf 5) (leaf 3))) (ask 35 (leaf 3) (ask 140 (leaf 3) part3_682))) (ask 2 (ask 77 (ask 16 (leaf 7) part3_141) (leaf 7)) (ask 9 (ask 84 part3_18 (leaf 7)) (ask 28 part3_664 part3_683))))

private def part3_685 : Tree :=
  (ask 26 (ask 6 (leaf 5) (ask 16 (leaf 5) (ask 36 (leaf 5) (leaf 2)))) (ask 16 (ask 86 (leaf 5) (ask 116 (leaf 5) part3_263)) (ask 6 (ask 86 (leaf 5) part3_568) (leaf 2))))

private def part3_686 : Tree :=
  (ask 16 (leaf 5) (leaf 7))

private def part3_687 : Tree :=
  (ask 196 (ask 11 (ask 26 (leaf 5) (ask 41 (leaf 5) (leaf 3))) (ask 26 (ask 41 (leaf 5) (leaf 3)) (leaf 3))) (ask 42 (leaf 3) (ask 63 (ask 8 (leaf 5) part3_243) (ask 2 (leaf 7) part3_686))))

private def part3_688 : Tree :=
  (ask 161 (leaf 5) (leaf 7))

private def part3_689 : Tree :=
  (ask 77 (leaf 2) (ask 147 (ask 6 (ask 12 (leaf 3) (leaf 2)) (leaf 2)) (ask 133 (ask 8 (leaf 5) part3_263) (ask 35 (leaf 5) part3_688))))

private def part3_690 : Tree :=
  (ask 12 (leaf 7) (leaf 3))

private def part3_691 : Tree :=
  (ask 54 (leaf 7) (ask 4 (leaf 3) (leaf 2)))

private def part3_692 : Tree :=
  (ask 4 (leaf 5) (leaf 2))

private def part3_693 : Tree :=
  (ask 28 (leaf 5) (ask 161 (leaf 5) (leaf 7)))

private def part3_694 : Tree :=
  (ask 36 (leaf 5) (leaf 3))

private def part3_695 : Tree :=
  (ask 77 (leaf 5) (leaf 7))

private def part3_696 : Tree :=
  (ask 63 (ask 98 (leaf 5) (leaf 7)) (ask 161 (ask 196 (leaf 5) (leaf 7)) (leaf 7)))

private def part3_697 : Tree :=
  (ask 19 (ask 40 (ask 28 (ask 5 part3_690 (leaf 3)) (ask 12 (leaf 7) part3_691)) (ask 175 (ask 4 part3_478 (leaf 2)) (ask 49 part3_692 part3_693))) (ask 61 (ask 196 (ask 6 (leaf 5) part3_694) (ask 63 part3_571 part3_688)) (ask 28 (ask 63 (leaf 5) part3_664) (ask 42 part3_695 part3_696))))

private def part3_698 : Tree :=
  (ask 98 (ask 8 (leaf 5) (ask 23 (leaf 5) (ask 38 (leaf 5) (leaf 3)))) (ask 203 (ask 8 (leaf 5) (ask 38 (leaf 5) part3_243)) (ask 42 (leaf 3) (ask 63 part3_228 (leaf 7)))))

private def part3_699 : Tree :=
  (ask 6 (leaf 7) (leaf 5))

private def part3_700 : Tree :=
  (ask 97 (leaf 7) (ask 43 (leaf 5) (leaf 3)))

private def part3_701 : Tree :=
  (ask 84 (leaf 3) (leaf 7))

private def part3_702 : Tree :=
  (ask 126 (ask 1 (leaf 5) (leaf 3)) (leaf 7))

private def part3_703 : Tree :=
  (ask 28 (ask 63 (leaf 5) (leaf 7)) (ask 35 (ask 70 (leaf 5) (leaf 7)) (ask 49 (ask 84 (leaf 5) (leaf 7)) (leaf 7))))

private def part3_704 : Tree :=
  (ask 42 (ask 84 (leaf 3) (ask 189 (leaf 3) (ask 63 part3_307 part3_695))) (ask 13 (ask 28 (ask 27 part3_699 (leaf 5)) (ask 63 part3_700 (leaf 7))) (ask 147 (ask 63 (leaf 3) part3_701) (ask 6 part3_702 part3_703))))

private def part3_705 : Tree :=
  (ask 10 (leaf 7) (ask 6 (leaf 3) (leaf 2)))

private def part3_706 : Tree :=
  (ask 8 (leaf 5) (ask 6 (leaf 3) (leaf 2)))

private def part3_707 : Tree :=
  (ask 17 (leaf 7) (leaf 5))

private def part3_708 : Tree :=
  (ask 133 (ask 8 (leaf 5) (leaf 2)) (ask 42 (leaf 3) (leaf 7)))

private def part3_709 : Tree :=
  (ask 52 (leaf 7) (leaf 5))

private def part3_710 : Tree :=
  (ask 35 (leaf 2) (leaf 7))

private def part3_711 : Tree :=
  (ask 49 (ask 84 (leaf 5) (leaf 7)) (ask 126 (ask 161 (leaf 5) (leaf 7)) (leaf 7)))

private def part3_712 : Tree :=
  (ask 63 (ask 105 (ask 24 (ask 42 (leaf 3) part3_705) (ask 18 part3_706 (leaf 2))) (ask 28 (ask 10 part3_707 (leaf 5)) (ask 10 (leaf 7) part3_708))) (ask 10 (ask 35 (ask 17 (leaf 7) part3_709) (leaf 7)) (ask 147 (ask 42 part3_141 part3_710) (ask 28 part3_664 part3_711))))

private def part3_713 : Tree :=
  (ask 196 (leaf 5) (leaf 7))

private def part3_714 : Tree :=
  (ask 196 (ask 6 (leaf 5) (leaf 3)) (ask 35 (leaf 2) (leaf 7)))

private def part3_715 : Tree :=
  (ask 35 (ask 70 (leaf 5) (leaf 7)) (ask 42 (ask 77 (leaf 5) (leaf 7)) (ask 49 (ask 84 (leaf 5) (leaf 7)) (leaf 7))))

private def part3_716 : Tree :=
  (ask 105 (leaf 5) (leaf 7))

private def part3_717 : Tree :=
  (ask 84 (ask 4 (leaf 5) (leaf 3)) (leaf 7))

private def part3_718 : Tree :=
  (ask 35 (ask 105 (leaf 5) (leaf 7)) (ask 42 (ask 77 (leaf 5) (leaf 7)) (leaf 7)))

private def part3_719 : Tree :=
  (ask 77 (ask 182 (ask 12 (leaf 5) (leaf 3)) (leaf 7)) (ask 49 (ask 84 (leaf 5) (leaf 7)) (leaf 7)))

private def part3_720 : Tree :=
  (ask 49 (ask 84 (leaf 5) (ask 119 (leaf 5) (leaf 7))) (ask 84 (ask 119 (leaf 5) (leaf 7)) (leaf 7)))

private def part3_721 : Tree :=
  (ask 112 (leaf 5) (leaf 7))

private def part3_722 : Tree :=
  (ask 84 (ask 119 (leaf 5) (leaf 7)) (leaf 7))

private def part3_723 : Tree :=
  (ask 126 (ask 161 (ask 196 (leaf 5) (leaf 7)) (leaf 7)) (leaf 7))

private def part3_724 : Tree :=
  (ask 8 (ask 28 (ask 63 (leaf 5) (leaf 7)) (leaf 7)) (ask 35 (ask 70 (ask 10 (leaf 5) (leaf 7)) (leaf 7)) (ask 42 (ask 77 part3_721 (leaf 7)) (ask 49 part3_722 part3_723))))

private def part3_725 : Tree :=
  (ask 1 (ask 8 (ask 126 (ask 15 (leaf 7) part3_1) (leaf 7)) (ask 126 (ask 161 (leaf 5) part3_713) (ask 31 part3_714 part3_715))) (ask 15 (ask 70 (ask 35 (leaf 5) part3_716) (ask 24 part3_717 part3_718)) (ask 17 (ask 42 part3_667 part3_719) (ask 24 part3_720 part3_724))))

private def part3_726 : Tree :=
  (ask 56 (ask 196 (ask 2 (ask 44 part3_677 (leaf 5)) (ask 86 (leaf 5) part3_678)) (ask 91 (ask 126 part3_679 part3_680) (ask 63 part3_681 part3_684))) (ask 91 (ask 126 (ask 161 part3_685 part3_687) (ask 105 part3_689 part3_697)) (ask 168 (ask 133 part3_698 part3_704) (ask 3 part3_712 part3_725))))

private def part3_727 : Tree :=
  (ask 3 (leaf 5) (ask 13 (leaf 5) (ask 23 (leaf 5) (ask 33 (leaf 5) (leaf 2)))))

private def part3_728 : Tree :=
  (ask 133 (ask 3 (leaf 5) (ask 18 (leaf 5) (ask 33 (leaf 5) (leaf 3)))) (ask 203 (ask 3 (leaf 5) (ask 18 (leaf 5) (leaf 3))) (ask 1 (leaf 7) (ask 8 (leaf 5) (leaf 7)))))

private def part3_729 : Tree :=
  (ask 168 (leaf 5) (ask 133 (ask 18 (leaf 5) (ask 48 (leaf 5) part3_263)) (ask 1 (leaf 7) (ask 8 (leaf 5) (leaf 7)))))

private def part3_730 : Tree :=
  (ask 4 (leaf 7) (ask 18 (leaf 5) (leaf 7)))

private def part3_731 : Tree :=
  (ask 49 (ask 84 (leaf 5) (leaf 7)) (ask 168 (ask 8 (leaf 5) (leaf 7)) (leaf 7)))

private def part3_732 : Tree :=
  (ask 133 (ask 168 (ask 8 (leaf 5) (ask 23 (leaf 5) (leaf 3))) (ask 49 (leaf 3) (ask 154 (leaf 3) part3_730))) (ask 1 (ask 91 (ask 8 (leaf 7) part3_109) (leaf 7)) (ask 15 (ask 105 part3_203 (leaf 7)) (ask 42 part3_695 part3_731))))

private def part3_733 : Tree :=
  (ask 13 (leaf 5) (leaf 2))

private def part3_734 : Tree :=
  (ask 18 (leaf 5) (leaf 3))

private def part3_735 : Tree :=
  (ask 168 (ask 3 (leaf 5) (ask 33 (leaf 5) (ask 1 (leaf 3) part3_733))) (ask 49 (ask 3 (ask 18 (leaf 5) (leaf 3)) (leaf 3)) (ask 203 (ask 3 (leaf 5) part3_734) (ask 154 (leaf 3) part3_730))))

private def part3_736 : Tree :=
  (ask 168 (leaf 5) (leaf 7))

private def part3_737 : Tree :=
  (ask 10 (leaf 7) (leaf 5))

private def part3_738 : Tree :=
  (ask 203 (leaf 5) (ask 70 (leaf 3) (leaf 7)))

private def part3_739 : Tree :=
  (ask 91 (leaf 3) (leaf 7))

private def part3_740 : Tree :=
  (ask 70 (ask 15 (leaf 5) (leaf 3)) (leaf 7))

private def part3_741 : Tree :=
  (ask 42 (ask 77 (leaf 5) (leaf 7)) (ask 56 (ask 91 (leaf 5) (leaf 7)) (ask 168 (ask 203 (leaf 5) (leaf 7)) (leaf 7))))

private def part3_742 : Tree :=
  (ask 49 (ask 70 (leaf 3) (ask 175 (leaf 3) (ask 154 part3_485 part3_736))) (ask 3 (ask 168 (ask 24 part3_737 (leaf 5)) (ask 24 (leaf 7) part3_738)) (ask 154 (ask 70 (leaf 3) part3_739) (ask 10 part3_740 part3_741))))

private def part3_743 : Tree :=
  (ask 27 (leaf 5) (ask 11 (leaf 3) (leaf 2)))

private def part3_744 : Tree :=
  (ask 9 (leaf 7) (ask 5 (leaf 3) (leaf 2)))

private def part3_745 : Tree :=
  (ask 9 (leaf 7) (leaf 5))

private def part3_746 : Tree :=
  (ask 77 (ask 12 (leaf 5) (leaf 3)) (ask 42 (leaf 2) (leaf 7)))

private def part3_747 : Tree :=
  (ask 183 (ask 29 (leaf 7) (leaf 5)) (ask 5 (leaf 3) (leaf 2)))

private def part3_748 : Tree :=
  (ask 91 (ask 6 (leaf 5) (leaf 3)) (leaf 7))

private def part3_749 : Tree :=
  (ask 35 (ask 70 (leaf 5) (leaf 7)) (ask 42 (ask 77 (leaf 5) (leaf 7)) (leaf 7)))

private def part3_750 : Tree :=
  (ask 182 (ask 56 (ask 77 (ask 5 (leaf 3) part3_743) (ask 23 part3_744 (leaf 2))) (ask 147 (ask 16 part3_745 (leaf 5)) (ask 51 (leaf 7) part3_746))) (ask 9 (ask 49 (ask 16 (leaf 7) part3_122) (leaf 7)) (ask 8 (ask 98 part3_747 (leaf 7)) (ask 1 part3_748 part3_749))))

private def part3_751 : Tree :=
  (ask 179 (ask 32 (leaf 7) (leaf 5)) (ask 1 (leaf 3) (leaf 2)))

private def part3_752 : Tree :=
  (ask 18 (ask 39 (leaf 7) (leaf 3)) (leaf 3))

private def part3_753 : Tree :=
  (ask 49 (ask 102 (leaf 7) (ask 9 (leaf 5) (leaf 3))) (leaf 7))

private def part3_754 : Tree :=
  (ask 35 (ask 70 (leaf 5) (leaf 7)) (ask 49 (ask 84 (leaf 5) (leaf 7)) (ask 98 (ask 168 (leaf 5) (leaf 7)) (leaf 7))))

private def part3_755 : Tree :=
  (ask 35 (ask 70 (leaf 5) (leaf 7)) (ask 56 (ask 91 (leaf 5) (leaf 7)) (leaf 7)))

private def part3_756 : Tree :=
  (ask 168 (leaf 5) (ask 203 (leaf 5) (leaf 7)))

private def part3_757 : Tree :=
  (ask 70 (ask 175 (ask 5 (leaf 5) (leaf 3)) (leaf 7)) (ask 168 (ask 203 (leaf 5) (leaf 7)) (leaf 7)))

private def part3_758 : Tree :=
  (ask 35 (ask 70 (leaf 5) (ask 105 (leaf 5) (leaf 7))) (ask 70 (ask 105 (leaf 5) (leaf 7)) (leaf 7)))

private def part3_759 : Tree :=
  (ask 91 (ask 126 (leaf 5) (leaf 7)) (leaf 7))

private def part3_760 : Tree :=
  (ask 98 (ask 168 (ask 203 (leaf 5) (leaf 7)) (leaf 7)) (leaf 7))

private def part3_761 : Tree :=
  (ask 9 (ask 49 (ask 84 (leaf 5) (leaf 7)) (leaf 7)) (ask 35 (ask 70 (ask 30 (leaf 5) (leaf 7)) (leaf 7)) (ask 42 (ask 77 part3_721 (leaf 7)) (ask 56 part3_759 part3_760))))

private def part3_762 : Tree :=
  (ask 4 (ask 154 (ask 114 (ask 119 (leaf 5) part3_751) (ask 112 part3_752 part3_753)) (ask 102 (leaf 7) (ask 16 part3_748 part3_754))) (ask 11 (ask 126 (ask 56 (leaf 5) part3_637) (ask 23 part3_652 part3_755)) (ask 58 (ask 98 part3_756 part3_757) (ask 25 part3_758 part3_761))))

private def part3_763 : Tree :=
  (ask 10 (leaf 5) (leaf 2))

private def part3_764 : Tree :=
  (ask 40 (leaf 7) (leaf 3))

private def part3_765 : Tree :=
  (ask 61 (leaf 7) (ask 10 (leaf 5) (leaf 3)))

private def part3_766 : Tree :=
  (ask 70 (ask 175 (leaf 5) (ask 26 (ask 19 (leaf 7) part3_394) (leaf 5))) (ask 175 (ask 47 (ask 26 part3_419 part3_763) (leaf 5)) (ask 56 (ask 19 part3_764 (leaf 3)) (ask 35 part3_765 (leaf 7)))))

private def part3_767 : Tree :=
  (ask 33 (leaf 7) (leaf 3))

private def part3_768 : Tree :=
  (ask 35 (ask 15 (leaf 5) (leaf 3)) (ask 91 (leaf 5) (leaf 7)))

private def part3_769 : Tree :=
  (ask 12 (leaf 7) (ask 117 (leaf 7) (ask 15 (leaf 5) (leaf 3))))

private def part3_770 : Tree :=
  (ask 12 (ask 33 (leaf 7) (leaf 3)) (leaf 3))

private def part3_771 : Tree :=
  (ask 175 (leaf 5) (ask 77 (leaf 3) (leaf 7)))

private def part3_772 : Tree :=
  (ask 182 (ask 12 (leaf 5) (leaf 3)) (leaf 7))

private def part3_773 : Tree :=
  (ask 49 (ask 84 (leaf 5) (leaf 7)) (ask 63 (ask 98 (leaf 5) (leaf 7)) (ask 70 (ask 175 (leaf 5) (leaf 7)) (leaf 7))))

private def part3_774 : Tree :=
  (ask 56 (ask 77 (ask 12 (ask 19 part3_767 (leaf 3)) (leaf 3)) (ask 182 (ask 12 part3_419 (leaf 3)) (ask 12 (leaf 7) part3_768))) (ask 35 (ask 26 (ask 75 part3_769 part3_770) (ask 70 (leaf 5) part3_771)) (ask 96 (leaf 7) (ask 77 part3_772 part3_773))))

private def part3_775 : Tree :=
  (ask 35 (leaf 5) (ask 42 (leaf 5) (leaf 7)))

private def part3_776 : Tree :=
  (ask 96 (leaf 7) (ask 2 (leaf 5) (leaf 2)))

private def part3_777 : Tree :=
  (ask 77 (ask 100 (leaf 7) (ask 22 (leaf 5) (leaf 3))) (leaf 7))

private def part3_778 : Tree :=
  (ask 9 (ask 84 (ask 4 (leaf 5) (leaf 3)) (leaf 7)) (ask 56 (ask 91 (leaf 5) (leaf 7)) (ask 63 (ask 98 (leaf 5) (leaf 7)) (leaf 7))))

private def part3_779 : Tree :=
  (ask 40 (ask 19 (leaf 7) (ask 54 (leaf 7) (ask 89 (leaf 7) part3_775))) (ask 145 (ask 77 (ask 26 (leaf 7) part3_776) (leaf 7)) (ask 112 (ask 42 (leaf 5) part3_695) (ask 2 part3_777 part3_778))))

private def part3_780 : Tree :=
  (ask 20 (leaf 5) (leaf 2))

private def part3_781 : Tree :=
  (ask 175 (ask 10 (leaf 5) (leaf 2)) (ask 56 (leaf 3) (leaf 7)))

private def part3_782 : Tree :=
  (ask 77 (leaf 3) (leaf 7))

private def part3_783 : Tree :=
  (ask 189 (ask 4 (leaf 5) (leaf 2)) (ask 56 (leaf 3) (leaf 7)))

private def part3_784 : Tree :=
  (ask 56 (ask 91 (leaf 5) (leaf 7)) (ask 63 (ask 98 (leaf 5) (leaf 7)) (ask 70 (ask 175 (leaf 5) (leaf 7)) (leaf 7))))

private def part3_785 : Tree :=
  (ask 22 (leaf 7) (ask 57 (leaf 7) (leaf 5)))

private def part3_786 : Tree :=
  (ask 56 (leaf 5) (ask 91 (leaf 5) (leaf 7)))

private def part3_787 : Tree :=
  (ask 49 (ask 154 (ask 9 (leaf 5) (leaf 3)) (ask 63 (leaf 2) (leaf 7))) (ask 56 (ask 91 (leaf 5) (leaf 7)) (ask 63 (ask 98 (leaf 5) (leaf 7)) (leaf 7))))

private def part3_788 : Tree :=
  (ask 98 (leaf 5) (ask 133 (leaf 5) (leaf 7)))

private def part3_789 : Tree :=
  (ask 98 (ask 203 (ask 3 (leaf 5) (leaf 3)) (leaf 7)) (ask 49 (ask 84 (leaf 5) (leaf 7)) (leaf 7)))

private def part3_790 : Tree :=
  (ask 98 (ask 133 (leaf 5) (leaf 7)) (leaf 7))

private def part3_791 : Tree :=
  (ask 70 (ask 105 (ask 175 (leaf 5) (leaf 7)) (leaf 7)) (leaf 7))

private def part3_792 : Tree :=
  (ask 42 (ask 77 (ask 112 (leaf 5) (leaf 7)) (leaf 7)) (ask 49 (ask 84 (ask 119 (leaf 5) (leaf 7)) (leaf 7)) (ask 56 (ask 91 part3_646 (leaf 7)) (ask 63 part3_790 part3_791))))

private def part3_793 : Tree :=
  (ask 35 (ask 105 (ask 70 (ask 10 (leaf 5) part3_780) (ask 49 (leaf 2) part3_781)) (ask 182 (ask 56 (leaf 3) part3_782) (ask 119 part3_783 part3_784))) (ask 1 (ask 120 (ask 56 part3_785 (leaf 7)) (ask 126 part3_786 part3_787)) (ask 8 (ask 63 part3_788 part3_789) (ask 29 part3_720 part3_792))))

private def part3_794 : Tree :=
  (ask 91 (ask 6 (leaf 5) (leaf 3)) (ask 63 (leaf 5) (leaf 7)))

private def part3_795 : Tree :=
  (ask 176 (ask 43 (leaf 7) (leaf 5)) (ask 4 (leaf 3) (leaf 2)))

private def part3_796 : Tree :=
  (ask 29 (ask 50 (leaf 7) (leaf 3)) (leaf 3))

private def part3_797 : Tree :=
  (ask 196 (ask 113 (leaf 7) (ask 11 (leaf 5) (leaf 3))) (leaf 7))

private def part3_798 : Tree :=
  (ask 49 (ask 29 (leaf 5) (leaf 3)) (leaf 7))

private def part3_799 : Tree :=
  (ask 35 (ask 70 (leaf 5) (leaf 7)) (ask 42 (ask 77 (leaf 5) (leaf 7)) (ask 56 (ask 126 (leaf 5) (leaf 7)) (leaf 7))))

private def part3_800 : Tree :=
  (ask 8 (ask 15 (leaf 7) (ask 120 (leaf 7) (ask 57 (leaf 7) part3_794))) (ask 91 (ask 131 (ask 56 (leaf 5) part3_795) (ask 133 part3_796 part3_797)) (ask 113 (leaf 7) (ask 19 part3_798 part3_799))))

private def part3_801 : Tree :=
  (ask 161 (ask 16 (leaf 5) (leaf 3)) (leaf 7))

private def part3_802 : Tree :=
  (ask 42 (ask 77 (leaf 5) (leaf 7)) (ask 49 (ask 84 (leaf 5) (leaf 7)) (ask 63 (ask 98 (leaf 5) (leaf 7)) (leaf 7))))

private def part3_803 : Tree :=
  (ask 10 (leaf 7) (ask 45 (leaf 7) (leaf 5)))

private def part3_804 : Tree :=
  (ask 63 (leaf 5) (ask 133 (leaf 5) (leaf 7)))

private def part3_805 : Tree :=
  (ask 12 (ask 42 (ask 2 (leaf 5) (leaf 3)) (leaf 7)) (ask 49 (ask 84 (leaf 5) (leaf 7)) (ask 63 (ask 133 (leaf 5) (leaf 7)) (ask 91 part3_646 (leaf 7)))))

private def part3_806 : Tree :=
  (ask 49 (leaf 5) (ask 119 (leaf 5) (leaf 7)))

private def part3_807 : Tree :=
  (ask 31 (ask 91 (ask 6 (leaf 5) (leaf 3)) (leaf 7)) (ask 42 (ask 77 (leaf 5) (leaf 7)) (ask 49 (ask 119 (leaf 5) (leaf 7)) (leaf 7))))

private def part3_808 : Tree :=
  (ask 42 (ask 77 (leaf 5) (ask 112 (leaf 5) (leaf 7))) (ask 77 (ask 112 (leaf 5) (leaf 7)) (ask 91 (ask 126 (leaf 5) (leaf 7)) (leaf 7))))

private def part3_809 : Tree :=
  (ask 91 (ask 126 (ask 161 (leaf 5) (leaf 7)) (leaf 7)) (leaf 7))

private def part3_810 : Tree :=
  (ask 26 (ask 91 (ask 126 (leaf 5) (ask 161 (leaf 5) (leaf 7))) (ask 126 (ask 161 (leaf 5) (leaf 7)) (leaf 7))) (ask 24 (ask 49 (ask 84 (leaf 5) (leaf 7)) (leaf 7)) (ask 42 (ask 77 part3_721 (leaf 7)) (ask 63 part3_790 part3_809))))

private def part3_811 : Tree :=
  (ask 56 (ask 91 (ask 126 (leaf 5) (ask 161 (leaf 5) part3_713)) (ask 196 (ask 126 (leaf 5) part3_688) (ask 26 part3_801 part3_802))) (ask 3 (ask 80 (ask 63 part3_803 (leaf 7)) (ask 98 part3_804 part3_805)) (ask 19 (ask 84 part3_806 part3_807) (ask 17 part3_808 part3_810))))

private def part3_812 : Tree :=
  (ask 114 (leaf 7) (ask 30 (leaf 7) (ask 12 (leaf 5) (leaf 3))))

private def part3_813 : Tree :=
  (ask 22 (leaf 5) (ask 121 (leaf 7) (ask 37 (leaf 5) (leaf 3))))

private def part3_814 : Tree :=
  (ask 56 (ask 37 (ask 58 (leaf 7) (leaf 3)) (leaf 3)) (ask 182 (ask 121 (leaf 7) (ask 22 (leaf 5) (leaf 3))) (leaf 7)))

private def part3_815 : Tree :=
  (ask 84 (leaf 5) (leaf 7))

private def part3_816 : Tree :=
  (ask 8 (ask 98 (ask 13 (leaf 5) (leaf 3)) (leaf 7)) (ask 12 (ask 42 (leaf 5) (leaf 7)) (ask 35 (ask 70 (leaf 5) (leaf 7)) (ask 49 part3_815 (leaf 7)))))

private def part3_817 : Tree :=
  (ask 147 (leaf 5) (ask 182 (leaf 5) (leaf 7)))

private def part3_818 : Tree :=
  (ask 42 (leaf 5) (ask 182 (leaf 5) (leaf 7)))

private def part3_819 : Tree :=
  (ask 8 (ask 98 (ask 3 (leaf 5) (leaf 2)) (leaf 7)) (ask 12 (ask 42 (leaf 5) (leaf 7)) (ask 49 (ask 84 (leaf 5) (leaf 7)) (leaf 7))))

private def part3_820 : Tree :=
  (ask 63 (leaf 5) (ask 98 (leaf 5) (leaf 7)))

private def part3_821 : Tree :=
  (ask 47 (ask 77 (ask 22 (leaf 5) (leaf 3)) (leaf 7)) (ask 49 (ask 84 (leaf 5) (leaf 7)) (ask 63 (ask 98 (leaf 5) (leaf 7)) (leaf 7))))

private def part3_822 : Tree :=
  (ask 22 (ask 42 (leaf 5) (ask 77 (leaf 5) (leaf 7))) (ask 42 (ask 147 (ask 37 (leaf 5) (leaf 3)) (leaf 7)) (ask 49 (ask 84 (leaf 5) (leaf 7)) (leaf 7))))

private def part3_823 : Tree :=
  (ask 119 (leaf 5) (leaf 7))

private def part3_824 : Tree :=
  (ask 63 (ask 98 (ask 133 (leaf 5) (leaf 7)) (leaf 7)) (leaf 7))

private def part3_825 : Tree :=
  (ask 19 (ask 49 (ask 84 (leaf 5) (ask 119 (leaf 5) (leaf 7))) (ask 84 (ask 119 (leaf 5) (leaf 7)) (leaf 7))) (ask 22 (ask 42 (ask 77 (leaf 5) (leaf 7)) (leaf 7)) (ask 49 (ask 84 part3_823 (leaf 7)) (ask 56 part3_759 part3_824))))

private def part3_826 : Tree :=
  (ask 65 (ask 16 (ask 77 (ask 9 (leaf 7) part3_812) (leaf 7)) (ask 77 (ask 112 part3_813 part3_814) (ask 121 (leaf 7) part3_816))) (ask 112 (ask 77 (ask 42 (leaf 5) part3_817) (ask 147 part3_818 part3_819)) (ask 8 (ask 133 part3_820 part3_821) (ask 12 part3_822 part3_825))))

private def part3_827 : Tree :=
  (ask 154 (leaf 5) (ask 189 (leaf 5) (leaf 7)))

private def part3_828 : Tree :=
  (ask 84 (leaf 5) (ask 189 (leaf 5) (leaf 7)))

private def part3_829 : Tree :=
  (ask 33 (ask 63 (ask 8 (leaf 5) (leaf 3)) (leaf 7)) (ask 84 (ask 189 (leaf 5) (leaf 7)) (leaf 7)))

private def part3_830 : Tree :=
  (ask 42 (leaf 3) (ask 63 (ask 13 (leaf 5) (leaf 3)) (ask 84 (leaf 5) (leaf 7))))

private def part3_831 : Tree :=
  (ask 133 (ask 63 (leaf 5) (ask 98 (leaf 5) (leaf 7))) (ask 63 (ask 168 (ask 13 (leaf 5) (leaf 3)) (leaf 7)) (leaf 7)))

private def part3_832 : Tree :=
  (ask 154 (ask 84 (leaf 5) (ask 119 (leaf 5) (leaf 7))) (ask 84 (ask 189 (ask 4 (leaf 5) (leaf 3)) (leaf 7)) (leaf 7)))

private def part3_833 : Tree :=
  (ask 84 (ask 119 (ask 154 (leaf 5) (leaf 7)) (leaf 7)) (leaf 7))

private def part3_834 : Tree :=
  (ask 8 (ask 63 (ask 98 (leaf 5) (leaf 7)) (leaf 7)) (ask 12 (ask 42 (ask 77 (leaf 5) (leaf 7)) (leaf 7)) (ask 35 (ask 70 part3_716 (leaf 7)) (ask 56 part3_759 part3_833))))

private def part3_835 : Tree :=
  (ask 133 (leaf 5) (ask 168 (leaf 5) (ask 203 (leaf 5) (leaf 7))))

private def part3_836 : Tree :=
  (ask 133 (ask 168 (leaf 5) (ask 203 (leaf 5) (leaf 7))) (ask 168 (ask 203 (leaf 5) (leaf 7)) (leaf 7)))

private def part3_837 : Tree :=
  (ask 168 (ask 98 (leaf 5) (ask 133 (leaf 5) (leaf 7))) (ask 98 (ask 203 (ask 3 (leaf 5) (leaf 3)) (leaf 7)) (leaf 7)))

private def part3_838 : Tree :=
  (ask 98 (ask 133 (ask 168 (leaf 5) (leaf 7)) (leaf 7)) (leaf 7))

private def part3_839 : Tree :=
  (ask 12 (ask 42 (ask 77 (leaf 5) (leaf 7)) (leaf 7)) (ask 16 (ask 56 (ask 91 (leaf 5) (leaf 7)) (leaf 7)) (ask 35 (ask 70 part3_716 (leaf 7)) (ask 49 part3_722 part3_838))))

private def part3_840 : Tree :=
  (ask 77 (ask 42 (leaf 5) (ask 112 (leaf 5) (leaf 7))) (ask 42 (ask 147 (ask 17 (leaf 5) (leaf 3)) (leaf 7)) (leaf 7)))

private def part3_841 : Tree :=
  (ask 16 (ask 56 (ask 91 (leaf 5) (leaf 7)) (leaf 7)) (ask 35 (ask 70 (ask 15 (leaf 5) (leaf 7)) (leaf 7)) (ask 42 (ask 77 part3_721 (leaf 7)) (ask 49 part3_722 part3_824))))

private def part3_842 : Tree :=
  (ask 35 (ask 70 (leaf 5) (leaf 7)) (leaf 7))

private def part3_843 : Tree :=
  (ask 19 (ask 49 (ask 84 (leaf 5) (leaf 7)) (leaf 7)) (ask 56 (ask 91 (ask 26 (leaf 5) (leaf 7)) (leaf 7)) (leaf 7)))

private def part3_844 : Tree :=
  (ask 121 (ask 56 (ask 91 (leaf 5) (ask 126 (leaf 5) (leaf 7))) (ask 91 (ask 196 part3_109 (leaf 7)) (leaf 7))) (ask 17 (leaf 7) (ask 3 (ask 63 part3_664 (leaf 7)) (ask 10 part3_842 part3_843))))

private def part3_845 : Tree :=
  (ask 31 (leaf 7) (ask 66 (leaf 7) (leaf 5)))

private def part3_846 : Tree :=
  (ask 49 (ask 84 (ask 19 (leaf 5) (leaf 7)) (leaf 7)) (ask 63 (ask 98 (ask 133 (leaf 5) (leaf 7)) (leaf 7)) (leaf 7)))

private def part3_847 : Tree :=
  (ask 70 (leaf 5) (ask 105 (leaf 5) (leaf 7)))

private def part3_848 : Tree :=
  (ask 70 (ask 105 (leaf 5) (leaf 7)) (leaf 7))

private def part3_849 : Tree :=
  (ask 49 (ask 84 (leaf 5) (leaf 7)) (leaf 7))

private def part3_850 : Tree :=
  (ask 35 (ask 70 (ask 30 (leaf 5) (leaf 7)) (leaf 7)) (leaf 7))

private def part3_851 : Tree :=
  (ask 84 (ask 44 (ask 11 (ask 18 (leaf 7) (leaf 5)) (leaf 5)) (ask 79 (ask 11 (leaf 7) (leaf 5)) (leaf 7))) (ask 119 (ask 154 (ask 11 (leaf 7) (leaf 5)) (leaf 7)) (leaf 7)))

private def part3_852 : Tree :=
  (ask 84 (ask 119 (ask 154 (ask 11 (leaf 7) (leaf 5)) (leaf 7)) (leaf 7)) (leaf 7))

private def part3_853 : Tree :=
  (ask 56 (ask 91 (ask 13 (leaf 7) (ask 48 (leaf 7) (leaf 5))) (leaf 7)) (leaf 7))

private def part3_854 : Tree :=
  (ask 44 (leaf 5) (leaf 7))

private def part3_855 : Tree :=
  (ask 13 (ask 63 (ask 98 (ask 41 (leaf 7) (leaf 5)) (leaf 7)) (leaf 7)) (ask 25 (ask 35 (ask 11 (leaf 7) part3_368) (leaf 7)) (ask 37 (ask 42 (leaf 5) (leaf 7)) (ask 49 part3_854 (leaf 7)))))

private def part3_856 : Tree :=
  (ask 3 (ask 17 (ask 63 (ask 98 part3_845 (leaf 7)) (leaf 7)) (ask 33 (ask 63 part3_788 part3_790) (ask 15 part3_842 part3_846))) (ask 10 (ask 15 (ask 35 part3_847 part3_848) (ask 19 part3_849 part3_850)) (ask 4 (ask 49 part3_851 part3_852) (ask 6 part3_853 part3_855))))

private def part3_857 : Tree :=
  (ask 9 (ask 49 (ask 119 (ask 84 (leaf 5) part3_827) (ask 154 part3_828 part3_829)) (ask 33 (ask 99 part3_830 part3_831) (ask 99 part3_832 part3_834))) (ask 8 (ask 63 (ask 98 part3_835 part3_836) (ask 68 part3_837 part3_839)) (ask 12 (ask 57 part3_840 part3_841) (ask 16 part3_844 part3_856))))

private def part3_858 : Tree :=
  (ask 28 (ask 63 (ask 98 (ask 168 part3_727 part3_728) (ask 203 part3_729 part3_732)) (ask 133 (ask 98 part3_735 part3_742) (ask 2 part3_750 part3_762))) (ask 5 (ask 140 (ask 105 part3_766 part3_774) (ask 12 part3_779 part3_793)) (ask 1 (ask 85 part3_800 part3_811) (ask 2 part3_826 part3_857))))

private def part3_859 : Tree :=
  (ask 0 (ask 7 (ask 14 (ask 21 part3_154 part3_212) (ask 84 part3_254 part3_282)) (ask 3 (ask 87 part3_335 part3_363) (ask 45 part3_393 part3_448))) (ask 7 (ask 4 (ask 130 part3_499 part3_527) (ask 32 part3_553 part3_605)) (ask 14 (ask 84 part3_629 part3_675) (ask 21 part3_726 part3_858))))

def errors3 : Tree := part3_859

theorem errors3_size : depth errors3 = 21 ∧ legal 210 [] errors3 = true := by decide +kernel

theorem errors3_2 : check errors3 3 2 = true := by decide +kernel

theorem errors3_3 : check errors3 3 3 = true := by decide +kernel

theorem errors3_5 : check errors3 3 5 = true := by decide +kernel

theorem errors3_7 : check errors3 3 7 = true := by decide +kernel

theorem errors3_solves : solves errors3 3 := by
  apply sound
  intro p hp
  simp at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact errors3_2
  · exact errors3_3
  · exact errors3_5
  · exact errors3_7

assert_kernel_only errors3_size
assert_kernel_only errors3_solves
end TetraStereo.Combinatorics.Universal.Recover.Adaptive
