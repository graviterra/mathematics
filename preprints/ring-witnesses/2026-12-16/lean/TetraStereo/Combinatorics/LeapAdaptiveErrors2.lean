import TetraStereo.Combinatorics.LeapAdaptiveTree

/-! # Decision certificate for 2 errors on 210 registered sites

Each ask node gives the site and subtrees for false and true. The kernel
checks every mixed prime block and all allowed response histories.
-/
namespace TetraStereo.Combinatorics.Universal.Recover.Adaptive
open Tree

set_option maxHeartbeats 12000000
set_option maxRecDepth 8000

private def part2_0 : Tree :=
  (ask 6 (ask 15 (ask 29 (leaf 7) (ask 19 (leaf 7) (leaf 5))) (ask 40 (leaf 7) (leaf 5))) (ask 56 (leaf 7) (ask 26 (leaf 7) (ask 11 (leaf 7) (leaf 5)))))

private def part2_1 : Tree :=
  (ask 63 (leaf 7) (ask 33 (leaf 7) (ask 18 (leaf 7) (leaf 5))))

private def part2_2 : Tree :=
  (ask 22 (leaf 7) (ask 32 (leaf 7) (leaf 5)))

private def part2_3 : Tree :=
  (ask 19 (leaf 7) (ask 54 (leaf 7) (leaf 5)))

private def part2_4 : Tree :=
  (ask 29 (leaf 7) (ask 64 (leaf 7) (leaf 5)))

private def part2_5 : Tree :=
  (ask 54 (ask 29 (leaf 7) (leaf 5)) (leaf 5))

private def part2_6 : Tree :=
  (ask 64 (leaf 7) (leaf 5))

private def part2_7 : Tree :=
  (ask 9 (leaf 5) (leaf 3))

private def part2_8 : Tree :=
  (ask 12 (ask 4 (ask 2 (ask 3 part2_0 part2_1) (ask 42 (leaf 7) part2_2)) (ask 49 (ask 84 (leaf 7) part2_3) (ask 19 part2_4 part2_5))) (ask 22 (ask 57 (ask 29 (leaf 7) part2_6) (ask 162 (leaf 7) part2_7)) (ask 57 (ask 92 (leaf 7) (leaf 5)) (leaf 5))))

private def part2_9 : Tree :=
  (ask 68 (leaf 7) (leaf 5))

private def part2_10 : Tree :=
  (ask 63 (ask 47 (ask 19 (ask 33 (leaf 7) part2_9) (ask 54 (leaf 7) (leaf 5))) (ask 77 (leaf 7) (ask 23 (leaf 5) (leaf 3)))) (ask 33 (ask 68 (leaf 7) (leaf 5)) (leaf 5)))

private def part2_11 : Tree :=
  (ask 33 (leaf 7) (ask 68 (leaf 7) (leaf 5)))

private def part2_12 : Tree :=
  (ask 61 (leaf 7) (leaf 5))

private def part2_13 : Tree :=
  (ask 56 (ask 12 (ask 19 (ask 26 part2_11 part2_12) (ask 54 (leaf 7) (leaf 5))) (ask 42 (leaf 7) (leaf 5))) (ask 26 (ask 61 (leaf 7) (leaf 5)) (leaf 5)))

private def part2_14 : Tree :=
  (ask 91 (leaf 7) (ask 196 (leaf 7) (ask 61 (leaf 7) (ask 4 (leaf 5) (leaf 3)))))

private def part2_15 : Tree :=
  (ask 98 (leaf 7) (leaf 5))

private def part2_16 : Tree :=
  (ask 35 (ask 49 (ask 56 (ask 63 (leaf 7) part2_15) (ask 91 (leaf 7) (leaf 5))) (ask 84 (leaf 7) (leaf 5))) (ask 119 (ask 70 (leaf 7) (leaf 5)) (ask 1 (leaf 3) (leaf 2))))

private def part2_17 : Tree :=
  (ask 42 (leaf 7) (ask 77 (leaf 7) (ask 112 (leaf 7) (leaf 5))))

private def part2_18 : Tree :=
  (ask 56 (ask 35 (leaf 7) (ask 12 (ask 8 (leaf 5) (leaf 3)) (leaf 7))) (ask 35 (ask 77 (leaf 7) (leaf 3)) (leaf 3)))

private def part2_19 : Tree :=
  (ask 175 (ask 35 (leaf 7) (ask 2 (leaf 5) (leaf 3))) (leaf 5))

private def part2_20 : Tree :=
  (ask 65 (leaf 7) (leaf 5))

private def part2_21 : Tree :=
  (ask 16 (ask 9 (ask 23 (ask 30 (leaf 7) part2_20) (ask 58 (leaf 7) (leaf 5))) (ask 44 (leaf 7) (leaf 5))) (ask 91 (leaf 7) (ask 4 (leaf 5) (leaf 3))))

private def part2_22 : Tree :=
  (ask 182 (leaf 7) (ask 56 (ask 42 (leaf 7) (leaf 5)) (ask 4 (leaf 3) (leaf 2))))

private def part2_23 : Tree :=
  (ask 49 (ask 70 (ask 168 (leaf 7) (leaf 5)) (leaf 3)) (leaf 3))

private def part2_24 : Tree :=
  (ask 3 (ask 1 (leaf 5) (leaf 3)) (leaf 5))

private def part2_25 : Tree :=
  (ask 133 (leaf 7) (ask 1 (leaf 5) (leaf 3)))

private def part2_26 : Tree :=
  (ask 28 (ask 5 (ask 1 (ask 8 part2_8 part2_10) (ask 85 part2_13 part2_14)) (ask 140 (ask 12 part2_16 part2_17) (ask 70 part2_18 part2_19))) (ask 63 (ask 133 (ask 2 part2_21 part2_22) (ask 98 part2_23 part2_24)) (ask 98 (ask 168 part2_25 (leaf 5)) (leaf 5))))

private def part2_27 : Tree :=
  (ask 66 (leaf 7) (leaf 5))

private def part2_28 : Tree :=
  (ask 10 (ask 17 (ask 24 (ask 31 (leaf 7) part2_27) (ask 59 (leaf 7) (leaf 5))) (ask 52 (leaf 7) (leaf 5))) (ask 35 (leaf 7) (leaf 5)))

private def part2_29 : Tree :=
  (ask 63 (leaf 7) (ask 105 (ask 28 (leaf 7) (leaf 5)) (ask 1 (leaf 3) (leaf 2))))

private def part2_30 : Tree :=
  (ask 42 (ask 63 (leaf 7) (ask 6 (leaf 5) (leaf 3))) (leaf 3))

private def part2_31 : Tree :=
  (ask 13 (ask 6 (leaf 5) (leaf 3)) (leaf 5))

private def part2_32 : Tree :=
  (ask 133 (ask 161 (leaf 7) (leaf 5)) (ask 19 (leaf 5) (ask 3 (leaf 3) (leaf 2))))

private def part2_33 : Tree :=
  (ask 9 (leaf 5) (ask 5 (leaf 3) (leaf 2)))

private def part2_34 : Tree :=
  (ask 161 (leaf 7) (ask 2 (leaf 5) (leaf 3)))

private def part2_35 : Tree :=
  (ask 5 (leaf 5) (leaf 2))

private def part2_36 : Tree :=
  (ask 56 (ask 91 (ask 168 (ask 3 part2_28 part2_29) (ask 28 part2_30 part2_31)) (ask 126 (ask 105 part2_32 (leaf 2)) (ask 26 part2_33 (leaf 5)))) (ask 196 (ask 91 (ask 63 part2_34 part2_7) (ask 6 part2_35 (leaf 5))) (leaf 5)))

private def part2_37 : Tree :=
  (ask 58 (leaf 7) (leaf 5))

private def part2_38 : Tree :=
  (ask 2 (ask 9 (ask 16 (ask 23 (leaf 7) part2_37) (ask 51 (leaf 7) (leaf 5))) (ask 119 (leaf 7) (leaf 5))) (ask 77 (leaf 7) (ask 182 (leaf 7) (ask 8 (leaf 5) (leaf 3)))))

private def part2_39 : Tree :=
  (ask 119 (ask 154 (leaf 7) (leaf 5)) (leaf 5))

private def part2_40 : Tree :=
  (ask 49 (ask 63 (leaf 7) (leaf 5)) (ask 1 (leaf 5) (leaf 3)))

private def part2_41 : Tree :=
  (ask 98 (ask 21 (ask 49 (leaf 7) (leaf 5)) (leaf 5)) (ask 2 (leaf 5) (leaf 3)))

private def part2_42 : Tree :=
  (ask 2 (leaf 5) (ask 6 (leaf 3) (leaf 2)))

private def part2_43 : Tree :=
  (ask 28 (ask 70 (leaf 7) (leaf 5)) (leaf 5))

private def part2_44 : Tree :=
  (ask 11 (leaf 5) (ask 1 (leaf 3) (leaf 2)))

private def part2_45 : Tree :=
  (ask 17 (leaf 5) (leaf 3))

private def part2_46 : Tree :=
  (ask 35 (ask 56 (ask 28 (ask 49 part2_38 part2_39) (ask 98 part2_40 (leaf 5))) (ask 196 (ask 77 part2_41 (leaf 3)) (ask 20 (leaf 5) part2_42))) (ask 182 (ask 56 (ask 119 part2_43 part2_44) (ask 2 part2_45 (leaf 3))) (leaf 3)))

private def part2_47 : Tree :=
  (ask 16 (ask 23 (leaf 7) (leaf 5)) (leaf 5))

private def part2_48 : Tree :=
  (ask 15 (leaf 5) (leaf 3))

private def part2_49 : Tree :=
  (ask 20 (leaf 5) (ask 4 (leaf 3) (leaf 2)))

private def part2_50 : Tree :=
  (ask 20 (leaf 5) (leaf 3))

private def part2_51 : Tree :=
  (ask 50 (leaf 5) (ask 10 (leaf 3) (leaf 2)))

private def part2_52 : Tree :=
  (ask 18 (leaf 5) (leaf 2))

private def part2_53 : Tree :=
  (ask 32 (leaf 5) (ask 4 (leaf 3) (leaf 2)))

private def part2_54 : Tree :=
  (ask 30 (ask 5 (leaf 5) (leaf 3)) (ask 16 (leaf 5) (leaf 7)))

private def part2_55 : Tree :=
  (ask 2 (ask 79 (ask 44 (ask 9 part2_47 part2_48) (ask 32 (leaf 5) part2_49)) (leaf 5)) (ask 100 (ask 4 (ask 5 part2_50 (leaf 3)) (ask 20 (leaf 5) part2_51)) (ask 23 (ask 8 part2_52 (leaf 2)) (ask 37 part2_53 part2_54))))

private def part2_56 : Tree :=
  (ask 1 (ask 15 (ask 22 (ask 29 (leaf 7) part2_6) (ask 57 (leaf 7) (leaf 5))) (ask 10 (leaf 7) (leaf 5))) (ask 136 (leaf 7) (ask 29 (ask 10 (leaf 5) (leaf 3)) (leaf 7))))

private def part2_57 : Tree :=
  (ask 59 (ask 94 (leaf 7) (leaf 5)) (leaf 5))

private def part2_58 : Tree :=
  (ask 59 (ask 87 (leaf 7) (leaf 5)) (ask 5 (leaf 5) (leaf 3)))

private def part2_59 : Tree :=
  (ask 52 (ask 24 (ask 66 (leaf 7) (leaf 5)) (leaf 5)) (ask 13 (leaf 5) (leaf 3)))

private def part2_60 : Tree :=
  (ask 25 (leaf 5) (ask 9 (leaf 3) (leaf 2)))

private def part2_61 : Tree :=
  (ask 17 (ask 24 (ask 38 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5))

private def part2_62 : Tree :=
  (ask 25 (leaf 5) (ask 5 (leaf 3) (leaf 2)))

private def part2_63 : Tree :=
  (ask 15 (leaf 3) (ask 5 (leaf 3) (leaf 2)))

private def part2_64 : Tree :=
  (ask 5 (ask 15 (leaf 3) (leaf 2)) (leaf 2))

private def part2_65 : Tree :=
  (ask 5 (leaf 3) (leaf 2))

private def part2_66 : Tree :=
  (ask 73 (ask 31 (ask 17 (ask 24 part2_56 part2_57) (ask 52 part2_58 (leaf 5))) (ask 101 (ask 10 part2_59 (leaf 3)) (ask 13 (leaf 5) part2_60))) (ask 10 (ask 115 (ask 31 part2_61 part2_62) (ask 9 part2_63 part2_64)) (ask 4 (ask 9 (leaf 3) part2_65) (leaf 3))))

private def part2_67 : Tree :=
  (ask 19 (ask 41 (ask 47 (leaf 7) (leaf 5)) (ask 14 (leaf 5) (leaf 3))) (ask 10 (leaf 5) (leaf 3)))

private def part2_68 : Tree :=
  (ask 47 (leaf 7) (ask 5 (leaf 5) (leaf 3)))

private def part2_69 : Tree :=
  (ask 5 (leaf 5) (ask 9 (leaf 3) (leaf 2)))

private def part2_70 : Tree :=
  (ask 57 (leaf 3) (ask 5 (leaf 5) (leaf 3)))

private def part2_71 : Tree :=
  (ask 8 (leaf 5) (ask 5 (leaf 5) (leaf 3)))

private def part2_72 : Tree :=
  (ask 40 (leaf 5) (ask 6 (leaf 3) (leaf 2)))

private def part2_73 : Tree :=
  (ask 19 (leaf 5) (ask 26 (leaf 5) (ask 33 (leaf 5) (leaf 7))))

private def part2_74 : Tree :=
  (ask 12 (ask 27 (ask 5 (ask 13 part2_67 (leaf 3)) (leaf 3)) (ask 117 (ask 132 (leaf 3) part2_68) (ask 42 part2_69 (leaf 5)))) (ask 138 (ask 27 (ask 42 part2_70 part2_71) (ask 42 part2_71 (leaf 5))) (ask 75 (ask 10 (leaf 5) part2_72) (ask 5 (leaf 5) part2_73))))

private def part2_75 : Tree :=
  (ask 26 (ask 47 (leaf 7) (leaf 5)) (ask 8 (leaf 5) (leaf 3)))

private def part2_76 : Tree :=
  (ask 13 (leaf 5) (ask 9 (leaf 3) (leaf 2)))

private def part2_77 : Tree :=
  (ask 15 (leaf 5) (leaf 2))

private def part2_78 : Tree :=
  (ask 25 (leaf 5) (leaf 3))

private def part2_79 : Tree :=
  (ask 55 (leaf 5) (ask 9 (leaf 3) (leaf 2)))

private def part2_80 : Tree :=
  (ask 55 (leaf 5) (ask 5 (leaf 3) (leaf 2)))

private def part2_81 : Tree :=
  (ask 4 (leaf 5) (leaf 3))

private def part2_82 : Tree :=
  (ask 5 (leaf 5) (ask 26 (leaf 5) (leaf 7)))

private def part2_83 : Tree :=
  (ask 12 (ask 208 (ask 33 (ask 19 part2_75 part2_76) (ask 5 part2_77 (leaf 2))) (ask 33 (ask 10 part2_78 (leaf 3)) (ask 25 (leaf 5) part2_79))) (ask 145 (leaf 5) (ask 110 (ask 25 (leaf 5) part2_80) (ask 54 part2_81 part2_82))))

private def part2_84 : Tree :=
  (ask 17 (leaf 3) (leaf 2))

private def part2_85 : Tree :=
  (ask 11 (leaf 3) (ask 17 (leaf 3) (leaf 2)))

private def part2_86 : Tree :=
  (ask 11 (ask 17 (leaf 3) (leaf 2)) (leaf 2))

private def part2_87 : Tree :=
  (ask 24 (leaf 5) (ask 31 (leaf 5) (ask 73 (leaf 5) (leaf 7))))

private def part2_88 : Tree :=
  (ask 15 (leaf 5) (ask 25 (leaf 5) (leaf 2)))

private def part2_89 : Tree :=
  (ask 15 (ask 25 (leaf 5) (leaf 2)) (leaf 2))

private def part2_90 : Tree :=
  (ask 29 (leaf 5) (ask 1 (leaf 3) (leaf 2)))

private def part2_91 : Tree :=
  (ask 31 (leaf 5) (ask 115 (leaf 5) (leaf 7)))

private def part2_92 : Tree :=
  (ask 66 (ask 1 (leaf 5) (ask 9 (leaf 3) (leaf 2))) (ask 59 (leaf 5) (leaf 7)))

private def part2_93 : Tree :=
  (ask 66 (leaf 5) (ask 101 (leaf 5) (leaf 7)))

private def part2_94 : Tree :=
  (ask 115 (leaf 5) (leaf 7))

private def part2_95 : Tree :=
  (ask 2 (ask 17 (ask 58 (leaf 7) (ask 22 (leaf 5) (leaf 3))) (leaf 7)) (ask 9 (ask 59 (leaf 5) (leaf 7)) (ask 66 (ask 101 (leaf 5) (leaf 7)) (ask 80 part2_94 (leaf 7)))))

private def part2_96 : Tree :=
  (ask 38 (ask 52 (ask 5 (ask 11 part2_84 (leaf 2)) (leaf 2)) (ask 122 (ask 5 part2_85 part2_86) (ask 80 part2_62 part2_87))) (ask 10 (ask 80 (ask 5 part2_88 part2_89) (ask 94 part2_90 part2_91)) (ask 24 (ask 199 (leaf 5) part2_92) (ask 31 part2_93 part2_95))))

private def part2_97 : Tree :=
  (ask 3 (ask 10 (ask 24 (ask 31 (leaf 7) part2_27) (ask 59 (leaf 7) (leaf 5))) (ask 60 (leaf 7) (leaf 5))) (ask 123 (leaf 7) (ask 59 (ask 6 (leaf 5) (leaf 3)) (leaf 7))))

private def part2_98 : Tree :=
  (ask 60 (ask 130 (leaf 7) (leaf 5)) (leaf 5))

private def part2_99 : Tree :=
  (ask 116 (ask 25 (leaf 7) (leaf 5)) (ask 8 (leaf 5) (leaf 3)))

private def part2_100 : Tree :=
  (ask 60 (ask 11 (ask 53 (leaf 7) (leaf 5)) (leaf 5)) (ask 9 (leaf 5) (leaf 3)))

private def part2_101 : Tree :=
  (ask 24 (leaf 5) (ask 10 (leaf 3) (leaf 2)))

private def part2_102 : Tree :=
  (ask 11 (ask 25 (ask 32 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5))

private def part2_103 : Tree :=
  (ask 24 (leaf 5) (ask 2 (leaf 3) (leaf 2)))

private def part2_104 : Tree :=
  (ask 16 (leaf 3) (ask 2 (leaf 3) (leaf 2)))

private def part2_105 : Tree :=
  (ask 2 (ask 16 (leaf 3) (leaf 2)) (leaf 2))

private def part2_106 : Tree :=
  (ask 2 (leaf 3) (leaf 2))

private def part2_107 : Tree :=
  (ask 102 (ask 18 (ask 11 (ask 25 part2_97 part2_98) (ask 81 part2_99 (leaf 5))) (ask 158 (ask 39 part2_100 (leaf 3)) (ask 12 (leaf 5) part2_101))) (ask 39 (ask 144 (ask 18 part2_102 part2_103) (ask 10 part2_104 part2_105)) (ask 3 (ask 10 (leaf 3) part2_106) (leaf 3))))

private def part2_108 : Tree :=
  (ask 3 (ask 11 (ask 45 (leaf 7) (leaf 5)) (ask 8 (leaf 5) (leaf 3))) (ask 9 (leaf 5) (leaf 3)))

private def part2_109 : Tree :=
  (ask 45 (leaf 7) (ask 9 (leaf 5) (leaf 3)))

private def part2_110 : Tree :=
  (ask 9 (leaf 5) (ask 1 (leaf 3) (leaf 2)))

private def part2_111 : Tree :=
  (ask 55 (leaf 3) (ask 9 (leaf 5) (leaf 3)))

private def part2_112 : Tree :=
  (ask 2 (leaf 5) (ask 14 (leaf 5) (leaf 3)))

private def part2_113 : Tree :=
  (ask 44 (leaf 5) (ask 16 (leaf 3) (leaf 2)))

private def part2_114 : Tree :=
  (ask 17 (leaf 5) (ask 24 (leaf 5) (ask 31 (leaf 5) (leaf 7))))

private def part2_115 : Tree :=
  (ask 10 (ask 25 (ask 17 (ask 39 part2_108 (leaf 3)) (leaf 3)) (ask 115 (ask 130 (leaf 3) part2_109) (ask 40 part2_110 (leaf 5)))) (ask 52 (ask 25 (ask 40 part2_111 part2_112) (ask 40 part2_112 (leaf 5))) (ask 199 (ask 14 (leaf 5) part2_113) (ask 3 (leaf 5) part2_114))))

private def part2_116 : Tree :=
  (ask 33 (ask 19 (leaf 7) (leaf 5)) (ask 6 (leaf 5) (leaf 3)))

private def part2_117 : Tree :=
  (ask 16 (leaf 5) (ask 2 (leaf 3) (leaf 2)))

private def part2_118 : Tree :=
  (ask 12 (leaf 5) (leaf 2))

private def part2_119 : Tree :=
  (ask 27 (leaf 5) (leaf 3))

private def part2_120 : Tree :=
  (ask 42 (leaf 5) (ask 2 (leaf 3) (leaf 2)))

private def part2_121 : Tree :=
  (ask 72 (leaf 5) (ask 2 (leaf 3) (leaf 2)))

private def part2_122 : Tree :=
  (ask 6 (leaf 5) (leaf 3))

private def part2_123 : Tree :=
  (ask 33 (leaf 5) (ask 82 (leaf 5) (leaf 7)))

private def part2_124 : Tree :=
  (ask 5 (ask 159 (ask 26 (ask 40 part2_116 part2_117) (ask 2 part2_118 (leaf 2))) (ask 14 (ask 12 part2_119 (leaf 3)) (ask 12 (leaf 5) part2_120))) (ask 12 (leaf 5) (ask 47 (ask 42 (leaf 5) part2_121) (ask 61 part2_122 part2_123))))

private def part2_125 : Tree :=
  (ask 22 (leaf 3) (leaf 2))

private def part2_126 : Tree :=
  (ask 16 (leaf 3) (ask 22 (leaf 3) (leaf 2)))

private def part2_127 : Tree :=
  (ask 16 (ask 22 (leaf 3) (leaf 2)) (leaf 2))

private def part2_128 : Tree :=
  (ask 12 (leaf 5) (ask 10 (leaf 3) (leaf 2)))

private def part2_129 : Tree :=
  (ask 11 (leaf 5) (ask 18 (leaf 5) (ask 60 (leaf 5) (leaf 7))))

private def part2_130 : Tree :=
  (ask 16 (leaf 5) (ask 26 (leaf 5) (leaf 2)))

private def part2_131 : Tree :=
  (ask 16 (ask 26 (leaf 5) (leaf 2)) (leaf 2))

private def part2_132 : Tree :=
  (ask 18 (leaf 5) (ask 2 (leaf 3) (leaf 2)))

private def part2_133 : Tree :=
  (ask 46 (leaf 5) (ask 67 (leaf 5) (leaf 7)))

private def part2_134 : Tree :=
  (ask 193 (ask 8 (leaf 5) (ask 10 (leaf 3) (leaf 2))) (ask 137 (leaf 5) (leaf 7)))

private def part2_135 : Tree :=
  (ask 18 (leaf 5) (ask 88 (leaf 5) (leaf 7)))

private def part2_136 : Tree :=
  (ask 81 (leaf 5) (leaf 7))

private def part2_137 : Tree :=
  (ask 3 (ask 18 (ask 80 (leaf 7) (ask 8 (leaf 5) (leaf 3))) (leaf 7)) (ask 17 (ask 102 (leaf 5) (leaf 7)) (ask 39 (ask 74 (leaf 5) (leaf 7)) (ask 46 part2_136 (leaf 7)))))

private def part2_138 : Tree :=
  (ask 25 (ask 39 (ask 10 (ask 16 part2_125 (leaf 2)) (leaf 2)) (ask 109 (ask 10 part2_126 part2_127) (ask 67 part2_128 part2_129))) (ask 11 (ask 81 (ask 6 part2_130 part2_131) (ask 53 part2_132 part2_133)) (ask 67 (ask 102 (leaf 5) part2_134) (ask 53 part2_135 part2_137))))

private def part2_139 : Tree :=
  (ask 30 (ask 16 (leaf 7) (leaf 5)) (ask 3 (leaf 5) (leaf 3)))

private def part2_140 : Tree :=
  (ask 13 (leaf 5) (ask 5 (leaf 3) (leaf 2)))

private def part2_141 : Tree :=
  (ask 19 (leaf 5) (leaf 2))

private def part2_142 : Tree :=
  (ask 19 (leaf 5) (leaf 3))

private def part2_143 : Tree :=
  (ask 49 (leaf 5) (ask 11 (leaf 3) (leaf 2)))

private def part2_144 : Tree :=
  (ask 49 (leaf 5) (ask 5 (leaf 3) (leaf 2)))

private def part2_145 : Tree :=
  (ask 16 (leaf 5) (ask 23 (leaf 5) (leaf 7)))

private def part2_146 : Tree :=
  (ask 2 (ask 100 (ask 23 (ask 37 part2_139 part2_140) (ask 9 part2_141 (leaf 2))) (ask 5 (ask 4 part2_142 (leaf 3)) (ask 19 (leaf 5) part2_143))) (ask 79 (leaf 5) (ask 44 (ask 19 (leaf 5) part2_144) (ask 9 part2_81 part2_145))))

private def part2_147 : Tree :=
  (ask 1 (leaf 5) (leaf 3))

private def part2_148 : Tree :=
  (ask 28 (leaf 5) (ask 70 (leaf 5) (leaf 7)))

private def part2_149 : Tree :=
  (ask 51 (leaf 5) (ask 5 (leaf 3) (leaf 2)))

private def part2_150 : Tree :=
  (ask 98 (ask 3 (leaf 5) (leaf 3)) (ask 21 (leaf 5) (ask 49 (leaf 5) (leaf 7))))

private def part2_151 : Tree :=
  (ask 49 (ask 9 (leaf 5) (leaf 3)) (ask 98 (leaf 5) (leaf 7)))

private def part2_152 : Tree :=
  (ask 119 (leaf 5) (ask 154 (leaf 5) (leaf 7)))

private def part2_153 : Tree :=
  (ask 98 (leaf 5) (leaf 7))

private def part2_154 : Tree :=
  (ask 2 (ask 77 (ask 100 (leaf 7) (ask 22 (leaf 5) (leaf 3))) (leaf 7)) (ask 9 (ask 119 (leaf 5) (leaf 7)) (ask 21 (ask 91 (leaf 5) (leaf 7)) (ask 63 part2_153 (leaf 7)))))

private def part2_155 : Tree :=
  (ask 35 (ask 182 (leaf 3) (ask 56 (ask 6 part2_147 (leaf 3)) (ask 119 part2_103 part2_148))) (ask 56 (ask 196 (ask 21 (leaf 5) part2_149) (ask 140 (leaf 3) part2_150)) (ask 28 (ask 63 (leaf 5) part2_151) (ask 49 part2_152 part2_154))))

private def part2_156 : Tree :=
  (ask 16 (leaf 5) (leaf 2))

private def part2_157 : Tree :=
  (ask 13 (leaf 5) (leaf 3))

private def part2_158 : Tree :=
  (ask 161 (ask 1 (leaf 5) (leaf 3)) (leaf 7))

private def part2_159 : Tree :=
  (ask 86 (leaf 5) (ask 6 (leaf 3) (leaf 2)))

private def part2_160 : Tree :=
  (ask 133 (ask 8 (leaf 5) (ask 4 (leaf 3) (leaf 2))) (ask 161 (leaf 5) (leaf 7)))

private def part2_161 : Tree :=
  (ask 8 (leaf 5) (ask 23 (leaf 5) (leaf 3)))

private def part2_162 : Tree :=
  (ask 42 (leaf 3) (ask 63 (ask 13 (leaf 5) (leaf 3)) (leaf 7)))

private def part2_163 : Tree :=
  (ask 63 (ask 38 (ask 10 (leaf 7) (leaf 5)) (ask 6 (leaf 3) (leaf 2))) (leaf 7))

private def part2_164 : Tree :=
  (ask 161 (leaf 5) (leaf 7))

private def part2_165 : Tree :=
  (ask 10 (ask 35 (leaf 5) (leaf 7)) (ask 42 (ask 77 (leaf 5) (leaf 7)) (ask 49 (ask 84 (leaf 5) (leaf 7)) (ask 126 part2_164 (leaf 7)))))

private def part2_166 : Tree :=
  (ask 56 (ask 196 (leaf 5) (ask 91 (ask 6 (leaf 5) part2_156) (ask 63 part2_157 part2_158))) (ask 91 (ask 126 (ask 26 (leaf 5) part2_159) (ask 35 (leaf 2) part2_160)) (ask 168 (ask 28 part2_161 part2_162) (ask 3 part2_163 part2_165))))

private def part2_167 : Tree :=
  (ask 133 (ask 8 (leaf 5) (leaf 3)) (leaf 7))

private def part2_168 : Tree :=
  (ask 3 (leaf 5) (ask 18 (leaf 5) (leaf 3)))

private def part2_169 : Tree :=
  (ask 49 (leaf 3) (ask 168 (leaf 5) (ask 70 (leaf 3) (leaf 7))))

private def part2_170 : Tree :=
  (ask 182 (ask 177 (ask 9 (leaf 7) (leaf 5)) (ask 5 (leaf 3) (leaf 2))) (leaf 7))

private def part2_171 : Tree :=
  (ask 168 (leaf 5) (leaf 7))

private def part2_172 : Tree :=
  (ask 16 (ask 91 (ask 6 (leaf 5) (leaf 3)) (leaf 7)) (ask 35 (ask 70 (leaf 5) (leaf 7)) (ask 49 (ask 84 (leaf 5) (leaf 7)) (ask 98 part2_171 (leaf 7)))))

private def part2_173 : Tree :=
  (ask 105 (leaf 5) (ask 12 (leaf 7) (ask 15 (leaf 5) (leaf 3))))

private def part2_174 : Tree :=
  (ask 56 (ask 19 (ask 12 (leaf 7) (leaf 3)) (leaf 3)) (ask 35 (ask 61 (leaf 7) (ask 10 (leaf 5) (leaf 3))) (leaf 7)))

private def part2_175 : Tree :=
  (ask 42 (ask 19 (leaf 7) (ask 54 (leaf 7) (leaf 5))) (leaf 7))

private def part2_176 : Tree :=
  (ask 35 (ask 105 (ask 10 (leaf 5) (leaf 2)) (ask 56 (leaf 3) (leaf 7))) (ask 49 (ask 84 (leaf 5) (leaf 7)) (ask 56 (ask 91 (leaf 5) (leaf 7)) (ask 63 part2_153 (leaf 7)))))

private def part2_177 : Tree :=
  (ask 91 (ask 8 (leaf 7) (ask 113 (leaf 7) (ask 11 (leaf 5) (leaf 3)))) (leaf 7))

private def part2_178 : Tree :=
  (ask 91 (ask 126 (leaf 5) (leaf 7)) (leaf 7))

private def part2_179 : Tree :=
  (ask 56 (ask 91 (leaf 5) (ask 126 (leaf 5) (leaf 7))) (ask 12 (ask 42 (leaf 5) (leaf 7)) (ask 49 (ask 84 (leaf 5) (leaf 7)) (ask 63 part2_153 part2_178))))

private def part2_180 : Tree :=
  (ask 133 (ask 63 (leaf 5) (ask 98 (leaf 5) (leaf 7))) (ask 47 (ask 77 (ask 22 (leaf 5) (leaf 3)) (leaf 7)) (ask 49 (ask 84 (leaf 5) (leaf 7)) (ask 63 part2_153 (leaf 7)))))

private def part2_181 : Tree :=
  (ask 2 (leaf 5) (leaf 3))

private def part2_182 : Tree :=
  (ask 84 (leaf 5) (leaf 7))

private def part2_183 : Tree :=
  (ask 11 (ask 18 (leaf 7) (leaf 5)) (leaf 5))

private def part2_184 : Tree :=
  (ask 119 (ask 11 (leaf 7) (leaf 5)) (leaf 7))

private def part2_185 : Tree :=
  (ask 77 (ask 9 (leaf 7) (leaf 5)) (leaf 7))

private def part2_186 : Tree :=
  (ask 63 (ask 98 (ask 17 (leaf 7) (leaf 5)) (leaf 7)) (leaf 7))

private def part2_187 : Tree :=
  (ask 6 (ask 56 (ask 13 (leaf 7) (ask 48 (leaf 7) (leaf 5))) (leaf 7)) (ask 15 (ask 35 (leaf 5) (leaf 7)) (ask 49 (ask 84 (leaf 5) (leaf 7)) (leaf 7))))

private def part2_188 : Tree :=
  (ask 12 (ask 77 (ask 42 (leaf 5) (ask 112 (leaf 5) (leaf 7))) (ask 42 (ask 147 part2_181 (leaf 7)) (ask 49 part2_182 (leaf 7)))) (ask 4 (ask 49 (ask 84 part2_183 part2_184) (ask 84 part2_184 (leaf 7))) (ask 2 (ask 42 part2_185 (leaf 7)) (ask 3 part2_186 part2_187))))

private def part2_189 : Tree :=
  (ask 28 (ask 63 (ask 98 (leaf 5) (ask 203 (leaf 5) part2_167)) (ask 133 (ask 98 part2_168 part2_169) (ask 2 part2_170 part2_172))) (ask 5 (ask 140 (ask 70 part2_173 part2_174) (ask 12 part2_175 part2_176)) (ask 1 (ask 85 part2_177 part2_179) (ask 8 part2_180 part2_188))))

private def part2_190 : Tree :=
  (ask 0 (ask 7 (ask 14 (ask 21 part2_26 part2_36) (ask 84 part2_46 part2_55)) (ask 3 (ask 122 part2_66 part2_74) (ask 45 part2_83 part2_96))) (ask 7 (ask 4 (ask 95 part2_107 part2_115) (ask 32 part2_124 part2_138)) (ask 14 (ask 84 part2_146 part2_155) (ask 21 part2_166 part2_189))))

def errors2 : Tree := part2_190

theorem errors2_size : depth errors2 = 16 ∧ legal 210 [] errors2 = true := by decide +kernel

theorem errors2_2 : check errors2 2 2 = true := by decide +kernel

theorem errors2_3 : check errors2 2 3 = true := by decide +kernel

theorem errors2_5 : check errors2 2 5 = true := by decide +kernel

theorem errors2_7 : check errors2 2 7 = true := by decide +kernel

theorem errors2_solves : solves errors2 2 := by
  apply sound
  intro p hp
  simp at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact errors2_2
  · exact errors2_3
  · exact errors2_5
  · exact errors2_7

assert_kernel_only errors2_size
assert_kernel_only errors2_solves
end TetraStereo.Combinatorics.Universal.Recover.Adaptive
