import TetraStereo.Combinatorics.LeapAdaptiveTree

/-! # Subtrees for the four-error query strategy, part 1 -/
namespace TetraStereo.Combinatorics.Universal.Recover.Adaptive
open Tree

def part4_0 : Tree :=
  (ask 49 (leaf 7) (ask 84 (leaf 7) (leaf 5)))

def part4_1 : Tree :=
  (ask 77 (leaf 7) (leaf 5))

def part4_2 : Tree :=
  (ask 23 (leaf 7) (ask 58 (leaf 7) (leaf 5)))

def part4_3 : Tree :=
  (ask 61 (leaf 7) (ask 96 (leaf 7) (leaf 5)))

def part4_4 : Tree :=
  (ask 58 (leaf 7) (leaf 5))

def part4_5 : Tree :=
  (ask 68 (leaf 7) (leaf 5))

def part4_6 : Tree :=
  (ask 33 (leaf 7) (leaf 5))

def part4_7 : Tree :=
  (ask 13 (ask 11 (ask 18 (ask 42 part4_0 part4_1) (ask 63 (leaf 7) part4_2)) (ask 56 (leaf 7) (ask 26 (leaf 7) part4_3))) (ask 63 (ask 98 (leaf 7) (ask 23 (leaf 7) part4_4)) (ask 23 (ask 33 (leaf 7) part4_5) (ask 58 part4_6 (leaf 5)))))

def part4_8 : Tree :=
  (ask 31 (leaf 7) (ask 66 (leaf 7) (leaf 5)))

def part4_9 : Tree :=
  (ask 11 (leaf 7) (leaf 5))

def part4_10 : Tree :=
  (ask 96 (leaf 7) (leaf 5))

def part4_11 : Tree :=
  (ask 26 (ask 27 (ask 23 (ask 51 (leaf 7) part4_8) (ask 38 (leaf 7) part4_4)) (leaf 7)) (ask 31 (ask 36 (leaf 7) (ask 61 (leaf 7) part4_9)) (ask 61 (ask 66 (leaf 7) part4_9) (ask 11 part4_10 (leaf 5)))))

def part4_12 : Tree :=
  (ask 45 (leaf 7) (ask 80 (leaf 7) (leaf 5)))

def part4_13 : Tree :=
  (ask 61 (leaf 7) (leaf 5))

def part4_14 : Tree :=
  (ask 34 (ask 23 (ask 26 (ask 30 (leaf 7) part4_12) (ask 31 (leaf 7) part4_13)) (ask 33 (leaf 7) (ask 58 (leaf 7) (leaf 5)))) (leaf 7))

def part4_15 : Tree :=
  (ask 29 (leaf 7) (ask 64 (leaf 7) (leaf 5)))

def part4_16 : Tree :=
  (ask 61 (leaf 7) (ask 6 (leaf 7) (leaf 5)))

def part4_17 : Tree :=
  (ask 27 (ask 11 (ask 23 (ask 44 (leaf 7) part4_15) (ask 33 (leaf 7) part4_4)) (ask 31 (leaf 7) (ask 26 (leaf 7) part4_16))) (leaf 7))

def part4_18 : Tree :=
  (ask 29 (ask 44 (leaf 7) (ask 59 (leaf 7) (ask 94 (leaf 7) (leaf 5)))) (ask 59 (ask 64 (leaf 7) (ask 99 (leaf 7) (leaf 5))) (ask 94 (ask 64 (leaf 7) (leaf 5)) (leaf 5))))

def part4_19 : Tree :=
  (ask 84 (leaf 7) (ask 24 (leaf 7) (ask 59 (leaf 7) (ask 94 (leaf 7) (leaf 5)))))

def part4_20 : Tree :=
  (ask 50 (leaf 7) (ask 85 (leaf 7) (leaf 5)))

def part4_21 : Tree :=
  (ask 24 (ask 23 (ask 26 (ask 30 (leaf 7) part4_20) (ask 31 (leaf 7) part4_13)) (ask 33 (leaf 7) (ask 58 (leaf 7) (leaf 5)))) (ask 29 (leaf 7) (ask 64 (leaf 7) (leaf 5))))

def part4_22 : Tree :=
  (ask 75 (leaf 7) (ask 110 (leaf 7) (leaf 5)))

def part4_23 : Tree :=
  (ask 40 (leaf 7) (ask 75 (leaf 7) (leaf 5)))

def part4_24 : Tree :=
  (ask 100 (ask 135 (leaf 7) (leaf 5)) (leaf 5))

def part4_25 : Tree :=
  (ask 10 (ask 4 (ask 20 (ask 6 part4_7 part4_11) (ask 27 part4_14 (leaf 7))) (ask 25 (ask 24 part4_17 part4_18) (ask 49 (leaf 7) part4_19))) (ask 45 (ask 27 (ask 32 part4_21 (leaf 7)) (leaf 7)) (ask 30 (ask 40 (leaf 7) part4_22) (ask 65 part4_23 part4_24))))

def part4_26 : Tree :=
  (ask 64 (leaf 7) (ask 99 (leaf 7) (leaf 5)))

def part4_27 : Tree :=
  (ask 20 (leaf 7) (leaf 5))

def part4_28 : Tree :=
  (ask 10 (ask 23 (ask 26 (ask 29 (leaf 7) part4_26) (ask 61 (leaf 7) part4_10)) (ask 33 (leaf 7) (ask 58 (leaf 7) (leaf 5)))) (ask 40 (leaf 7) (ask 30 (leaf 7) (ask 65 (leaf 7) part4_27))))

def part4_29 : Tree :=
  (ask 92 (leaf 7) (leaf 5))

def part4_30 : Tree :=
  (ask 107 (leaf 7) (leaf 5))

def part4_31 : Tree :=
  (ask 107 (leaf 7) (ask 11 (leaf 5) (leaf 3)))

def part4_32 : Tree :=
  (ask 82 (leaf 7) (leaf 5))

def part4_33 : Tree :=
  (ask 47 (ask 22 (ask 27 (ask 32 part4_28 (leaf 7)) (leaf 7)) (ask 37 (leaf 7) (ask 57 (leaf 7) part4_29))) (ask 92 (ask 37 (leaf 7) (ask 72 (leaf 7) part4_30)) (ask 22 (ask 152 (leaf 7) part4_31) (ask 57 part4_32 (leaf 5)))))

def part4_34 : Tree :=
  (ask 78 (leaf 7) (ask 113 (leaf 7) (leaf 5)))

def part4_35 : Tree :=
  (ask 27 (leaf 7) (leaf 5))

def part4_36 : Tree :=
  (ask 17 (ask 29 (ask 26 (ask 43 (leaf 7) part4_34) (ask 61 (leaf 7) part4_10)) (ask 44 (leaf 7) (ask 64 (leaf 7) (leaf 5)))) (ask 37 (leaf 7) (ask 22 (leaf 7) (ask 57 (leaf 7) part4_35))))

def part4_37 : Tree :=
  (ask 68 (leaf 7) (ask 103 (leaf 7) (leaf 5)))

def part4_38 : Tree :=
  (ask 103 (ask 78 (leaf 7) (leaf 5)) (leaf 5))

def part4_39 : Tree :=
  (ask 58 (leaf 7) (ask 93 (leaf 7) (leaf 5)))

def part4_40 : Tree :=
  (ask 93 (ask 78 (leaf 7) (leaf 5)) (leaf 5))

def part4_41 : Tree :=
  (ask 43 (leaf 7) (ask 78 (leaf 7) (leaf 5)))

def part4_42 : Tree :=
  (ask 103 (ask 138 (leaf 7) (leaf 5)) (leaf 5))

def part4_43 : Tree :=
  (ask 68 (ask 128 (leaf 7) (leaf 5)) (leaf 5))

def part4_44 : Tree :=
  (ask 23 (ask 33 (ask 20 (ask 25 part4_36 (leaf 7)) (leaf 7)) (ask 43 (ask 58 (leaf 7) part4_37) (ask 68 part4_34 part4_38))) (ask 33 (ask 43 (ask 68 (leaf 7) part4_39) (ask 58 part4_34 part4_40)) (ask 58 (ask 68 part4_41 part4_42) (ask 93 part4_43 (leaf 5)))))

def part4_45 : Tree :=
  (ask 50 (leaf 7) (ask 85 (leaf 7) (ask 120 (leaf 7) (leaf 5))))

def part4_46 : Tree :=
  (ask 33 (leaf 7) (ask 68 (leaf 7) (leaf 5)))

def part4_47 : Tree :=
  (ask 93 (ask 128 (leaf 7) (leaf 5)) (leaf 5))

def part4_48 : Tree :=
  (ask 17 (ask 24 (ask 23 (ask 33 part4_45 part4_37) (ask 58 part4_46 part4_47)) (ask 63 (leaf 7) (ask 23 (leaf 7) part4_39))) (ask 63 (leaf 7) (ask 98 (leaf 7) (ask 23 (leaf 7) part4_39))))

def part4_49 : Tree :=
  (ask 65 (leaf 7) (ask 100 (leaf 7) (leaf 5)))

def part4_50 : Tree :=
  (ask 24 (leaf 7) (leaf 5))

def part4_51 : Tree :=
  (ask 4 (ask 26 (ask 22 (ask 30 (leaf 7) part4_49) (ask 57 (leaf 7) part4_29)) (ask 36 (leaf 7) (ask 61 (leaf 7) (leaf 5)))) (ask 44 (leaf 7) (ask 54 (leaf 7) (ask 89 (leaf 7) part4_50))))

def part4_52 : Tree :=
  (ask 93 (leaf 7) (leaf 5))

def part4_53 : Tree :=
  (ask 99 (leaf 7) (leaf 5))

def part4_54 : Tree :=
  (ask 114 (leaf 7) (leaf 5))

def part4_55 : Tree :=
  (ask 79 (leaf 7) (leaf 5))

def part4_56 : Tree :=
  (ask 29 (ask 23 (ask 3 (ask 13 part4_51 (leaf 7)) (leaf 7)) (ask 68 (leaf 7) (ask 58 (leaf 7) part4_52))) (ask 44 (ask 54 (leaf 7) (ask 64 (leaf 7) part4_53)) (ask 64 (ask 79 (leaf 7) part4_54) (ask 99 part4_55 (leaf 5)))))

def part4_57 : Tree :=
  (ask 68 (ask 54 (ask 23 (leaf 7) (ask 58 (leaf 7) part4_52)) (ask 29 (leaf 7) (ask 89 (leaf 7) (leaf 5)))) (ask 23 (ask 43 (leaf 7) (ask 78 (leaf 7) (leaf 5))) (ask 58 (ask 43 (leaf 7) (leaf 5)) (leaf 5))))

def part4_58 : Tree :=
  (ask 134 (leaf 7) (leaf 5))

def part4_59 : Tree :=
  (ask 13 (leaf 5) (leaf 3))

def part4_60 : Tree :=
  (ask 79 (ask 23 (ask 64 (leaf 7) (ask 99 (leaf 7) part4_58)) (ask 58 (leaf 7) (ask 93 (leaf 7) (leaf 5)))) (ask 44 (ask 184 (leaf 7) (ask 64 (leaf 7) part4_59)) (ask 114 (ask 149 (leaf 7) (leaf 5)) (leaf 5))))

def part4_61 : Tree :=
  (ask 64 (ask 44 (ask 99 (leaf 7) (ask 134 (leaf 7) (leaf 5))) (ask 79 (ask 99 (leaf 7) (leaf 5)) (leaf 5))) (ask 99 (ask 134 (ask 44 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5)))

def part4_62 : Tree :=
  (ask 4 (ask 26 (ask 23 (ask 40 (leaf 7) part4_22) (ask 58 (leaf 7) part4_52)) (ask 36 (leaf 7) (ask 61 (leaf 7) (leaf 5)))) (ask 29 (leaf 7) (ask 54 (leaf 7) (ask 89 (leaf 7) part4_50))))

def part4_63 : Tree :=
  (ask 100 (leaf 7) (leaf 5))

def part4_64 : Tree :=
  (ask 110 (leaf 7) (leaf 5))

def part4_65 : Tree :=
  (ask 75 (leaf 7) (leaf 5))

def part4_66 : Tree :=
  (ask 30 (ask 22 (ask 17 (ask 27 part4_62 (leaf 7)) (leaf 7)) (ask 47 (leaf 7) (ask 57 (leaf 7) part4_29))) (ask 40 (ask 50 (leaf 7) (ask 65 (leaf 7) part4_63)) (ask 65 (ask 75 (leaf 7) part4_64) (ask 100 part4_65 (leaf 5)))))

def part4_67 : Tree :=
  (ask 78 (ask 50 (ask 23 (leaf 7) (ask 58 (leaf 7) part4_52)) (ask 30 (leaf 7) (ask 85 (leaf 7) (leaf 5)))) (ask 23 (ask 33 (leaf 7) (ask 68 (leaf 7) (leaf 5))) (ask 58 (ask 33 (leaf 7) (leaf 5)) (leaf 5))))

def part4_68 : Tree :=
  (ask 55 (leaf 7) (leaf 5))

def part4_69 : Tree :=
  (ask 6 (ask 13 (ask 20 (ask 34 (leaf 7) part4_15) (ask 40 (leaf 7) part4_68)) (ask 33 (leaf 7) (ask 68 (leaf 7) (leaf 5)))) (leaf 7))

def part4_70 : Tree :=
  (ask 29 (ask 44 (leaf 7) (ask 79 (leaf 7) (leaf 5))) (ask 64 (ask 99 (leaf 7) (leaf 5)) (leaf 5)))

def part4_71 : Tree :=
  (ask 19 (ask 33 (ask 40 (leaf 7) (ask 75 (leaf 7) part4_64)) (ask 68 (leaf 7) (ask 103 (leaf 7) (leaf 5)))) (ask 44 (leaf 7) (ask 54 (leaf 7) (leaf 5))))

def part4_72 : Tree :=
  (ask 40 (ask 75 (leaf 7) (ask 180 (leaf 7) (ask 3 (leaf 5) (leaf 3)))) (ask 75 (ask 110 (leaf 7) (leaf 5)) (leaf 5)))

def part4_73 : Tree :=
  (ask 40 (ask 75 (leaf 7) (ask 110 (leaf 7) (leaf 5))) (ask 75 (ask 110 (leaf 7) (leaf 5)) (leaf 5)))

def part4_74 : Tree :=
  (ask 100 (ask 40 (ask 135 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5))

def part4_75 : Tree :=
  (ask 15 (ask 19 (ask 3 (ask 17 part4_25 part4_33) (ask 10 part4_44 part4_48)) (ask 124 (ask 33 part4_56 part4_57) (ask 29 part4_60 part4_61))) (ask 120 (ask 19 (ask 43 part4_66 part4_67) (ask 54 part4_69 part4_70)) (ask 65 (ask 30 part4_71 part4_72) (ask 30 part4_73 part4_74))))

def part4_76 : Tree :=
  (ask 71 (leaf 7) (ask 106 (leaf 7) (leaf 5)))

def part4_77 : Tree :=
  (ask 103 (leaf 7) (leaf 5))

def part4_78 : Tree :=
  (ask 4 (ask 30 (ask 33 (ask 36 (leaf 7) part4_76) (ask 68 (leaf 7) part4_77)) (ask 40 (leaf 7) (ask 65 (leaf 7) (leaf 5)))) (ask 29 (leaf 7) (ask 44 (leaf 7) (ask 79 (leaf 7) part4_50))))

def part4_79 : Tree :=
  (ask 106 (leaf 7) (leaf 5))

def part4_80 : Tree :=
  (ask 71 (leaf 7) (leaf 5))

def part4_81 : Tree :=
  (ask 26 (ask 22 (ask 17 (ask 27 part4_78 (leaf 7)) (leaf 7)) (ask 37 (leaf 7) (ask 57 (leaf 7) part4_29))) (ask 36 (ask 51 (leaf 7) (ask 61 (leaf 7) part4_10)) (ask 61 (ask 71 (leaf 7) part4_79) (ask 96 part4_80 (leaf 5)))))

def part4_82 : Tree :=
  (ask 58 (ask 51 (ask 33 (leaf 7) (ask 68 (leaf 7) part4_77)) (ask 26 (leaf 7) (ask 86 (leaf 7) (leaf 5)))) (ask 33 (ask 43 (leaf 7) (ask 78 (leaf 7) (leaf 5))) (ask 68 (ask 43 (leaf 7) (leaf 5)) (leaf 5))))

def part4_83 : Tree :=
  (ask 30 (leaf 7) (ask 65 (leaf 7) (leaf 5)))

def part4_84 : Tree :=
  (ask 53 (leaf 7) (leaf 5))

def part4_85 : Tree :=
  (ask 4 (ask 11 (ask 18 (ask 25 (leaf 7) part4_83) (ask 23 (leaf 7) part4_84)) (ask 36 (leaf 7) (ask 71 (leaf 7) (leaf 5)))) (leaf 7))

def part4_86 : Tree :=
  (ask 30 (ask 40 (leaf 7) (ask 75 (leaf 7) (leaf 5))) (ask 65 (ask 100 (leaf 7) (leaf 5)) (leaf 5)))

def part4_87 : Tree :=
  (ask 26 (ask 29 (leaf 7) (ask 64 (leaf 7) (leaf 5))) (ask 36 (leaf 7) (leaf 5)))

def part4_88 : Tree :=
  (ask 27 (ask 32 (ask 15 (ask 23 part4_87 part4_6) (ask 30 (leaf 7) (leaf 5))) (leaf 7)) (leaf 7))

def part4_89 : Tree :=
  (ask 79 (leaf 7) (ask 184 (leaf 7) (ask 10 (leaf 5) (leaf 3))))

def part4_90 : Tree :=
  (ask 64 (ask 44 (leaf 7) (leaf 5)) (leaf 5))

def part4_91 : Tree :=
  (ask 113 (leaf 7) (leaf 5))

def part4_92 : Tree :=
  (ask 15 (ask 26 (ask 43 (leaf 7) (ask 78 (leaf 7) part4_91)) (ask 61 (leaf 7) (ask 96 (leaf 7) (leaf 5)))) (ask 40 (leaf 7) (ask 50 (leaf 7) (leaf 5))))

def part4_93 : Tree :=
  (ask 64 (leaf 7) (ask 124 (leaf 7) (ask 10 (leaf 5) (leaf 3))))

def part4_94 : Tree :=
  (ask 36 (ask 61 (leaf 7) (ask 46 (leaf 7) (ask 10 (leaf 5) (leaf 3)))) (ask 11 (ask 71 (leaf 7) (leaf 5)) (leaf 5)))

def part4_95 : Tree :=
  (ask 19 (ask 106 (leaf 7) (ask 61 (leaf 7) (ask 10 (leaf 5) (leaf 3)))) (ask 40 (ask 22 (leaf 7) (leaf 3)) (leaf 3)))

def part4_96 : Tree :=
  (ask 61 (leaf 7) (ask 166 (leaf 7) (ask 4 (leaf 5) (leaf 3))))

def part4_97 : Tree :=
  (ask 71 (ask 106 (leaf 7) (leaf 5)) (leaf 5))

def part4_98 : Tree :=
  (ask 36 (ask 96 (leaf 7) (leaf 5)) (leaf 5))

def part4_99 : Tree :=
  (ask 121 (ask 19 (ask 15 (ask 23 part4_81 part4_82) (ask 50 part4_85 part4_86)) (ask 124 (ask 17 part4_88 (leaf 7)) (ask 29 part4_89 part4_90))) (ask 56 (ask 91 (ask 19 part4_92 part4_93) (ask 4 part4_94 part4_95)) (ask 26 (ask 36 part4_96 part4_97) (ask 61 part4_98 (leaf 5)))))

def part4_100 : Tree :=
  (ask 77 (leaf 7) (ask 112 (leaf 7) (leaf 5)))

def part4_101 : Tree :=
  (ask 121 (leaf 7) (ask 11 (leaf 7) (leaf 5)))

def part4_102 : Tree :=
  (ask 18 (leaf 7) (leaf 5))

def part4_103 : Tree :=
  (ask 3 (ask 6 (ask 30 (ask 42 (leaf 7) part4_100) (ask 65 (leaf 7) part4_63)) (ask 51 (leaf 7) (ask 86 (leaf 7) part4_101))) (ask 58 (leaf 7) (ask 93 (leaf 7) (ask 128 (leaf 7) part4_102))))

def part4_104 : Tree :=
  (ask 184 (leaf 7) (leaf 5))

def part4_105 : Tree :=
  (ask 44 (ask 29 (ask 4 (ask 19 part4_103 (leaf 7)) (leaf 7)) (ask 64 (leaf 7) (ask 99 (leaf 7) part4_58))) (ask 79 (ask 114 (leaf 7) (ask 149 (leaf 7) part4_104)) (ask 114 (ask 149 (leaf 7) part4_104) (ask 149 part4_104 (leaf 5)))))

def part4_106 : Tree :=
  (ask 92 (ask 29 (ask 37 (leaf 7) (ask 72 (leaf 7) part4_30)) (ask 64 (leaf 7) (ask 99 (leaf 7) (leaf 5)))) (ask 127 (ask 162 (leaf 7) (ask 197 (leaf 7) (leaf 5))) (ask 162 (ask 197 (leaf 7) (leaf 5)) (leaf 5))))

def part4_107 : Tree :=
  (ask 163 (leaf 7) (leaf 5))

def part4_108 : Tree :=
  (ask 37 (ask 29 (ask 93 (leaf 7) (ask 128 (leaf 7) part4_107)) (ask 64 (leaf 7) (ask 99 (leaf 7) (leaf 5)))) (ask 72 (leaf 7) (ask 107 (leaf 7) (leaf 5))))

def part4_109 : Tree :=
  (ask 43 (ask 63 (leaf 7) (ask 93 (leaf 7) (leaf 5))) (ask 93 (ask 128 (leaf 7) (leaf 5)) (leaf 5)))

def part4_110 : Tree :=
  (ask 23 (ask 29 (ask 30 (leaf 7) (ask 65 (leaf 7) (leaf 5))) (ask 64 (leaf 7) (leaf 5))) (ask 58 (leaf 7) (leaf 5)))

def part4_111 : Tree :=
  (ask 11 (ask 26 (ask 31 (ask 22 part4_110 part4_29) (leaf 7)) (leaf 7)) (leaf 7))

def part4_112 : Tree :=
  (ask 30 (leaf 7) (ask 135 (leaf 7) (ask 3 (leaf 5) (leaf 3))))

def part4_113 : Tree :=
  (ask 50 (ask 30 (leaf 7) (leaf 5)) (leaf 5))

def part4_114 : Tree :=
  (ask 37 (ask 29 (ask 51 (leaf 7) (ask 86 (leaf 7) (leaf 5))) (ask 64 (leaf 7) (leaf 5))) (ask 72 (leaf 7) (leaf 5)))

def part4_115 : Tree :=
  (ask 50 (leaf 7) (leaf 5))

def part4_116 : Tree :=
  (ask 13 (ask 18 (ask 33 (ask 15 part4_114 part4_115) (leaf 7)) (leaf 7)) (leaf 7))

def part4_117 : Tree :=
  (ask 91 (leaf 7) (ask 4 (leaf 5) (leaf 3)))

def part4_118 : Tree :=
  (ask 16 (ask 15 (ask 23 (ask 22 part4_105 part4_106) (ask 58 part4_108 part4_109)) (ask 120 (ask 6 part4_111 (leaf 7)) (ask 65 part4_112 part4_113))) (ask 121 (ask 23 (ask 3 part4_116 (leaf 7)) (ask 43 (leaf 7) part4_4)) (ask 36 (ask 106 (leaf 7) part4_117) (ask 71 part4_79 (leaf 5)))))

def part4_119 : Tree :=
  (ask 22 (ask 23 (ask 29 (leaf 7) (ask 64 (leaf 7) (leaf 5))) (ask 58 (leaf 7) (leaf 5))) (ask 92 (leaf 7) (leaf 5)))

def part4_120 : Tree :=
  (ask 36 (leaf 7) (leaf 5))

def part4_121 : Tree :=
  (ask 20 (ask 25 (ask 40 (ask 16 part4_119 part4_120) (leaf 7)) (leaf 7)) (leaf 7))

def part4_122 : Tree :=
  (ask 120 (leaf 7) (ask 3 (leaf 5) (leaf 3)))

def part4_123 : Tree :=
  (ask 72 (leaf 7) (ask 87 (leaf 7) (ask 6 (leaf 5) (leaf 3))))

def part4_124 : Tree :=
  (ask 17 (ask 72 (leaf 7) (leaf 5)) (leaf 5))

def part4_125 : Tree :=
  (ask 72 (leaf 7) (ask 177 (leaf 7) (ask 6 (leaf 5) (leaf 3))))

def part4_126 : Tree :=
  (ask 30 (ask 51 (leaf 7) (leaf 3)) (leaf 3))

def part4_127 : Tree :=
  (ask 162 (leaf 7) (ask 3 (leaf 5) (leaf 3)))

def part4_128 : Tree :=
  (ask 72 (leaf 7) (leaf 5))

def part4_129 : Tree :=
  (ask 112 (ask 162 (ask 15 (ask 10 part4_121 (leaf 7)) (ask 30 (leaf 7) part4_122)) (ask 3 (ask 37 part4_123 part4_124) (ask 93 part4_125 part4_126))) (ask 37 (ask 142 (ask 42 (leaf 7) part4_127) (ask 22 part4_128 (leaf 5))) (ask 22 (ask 72 part4_29 (leaf 5)) (leaf 5))))

def part4_130 : Tree :=
  (ask 100 (leaf 7) (ask 135 (leaf 7) (leaf 5)))

def part4_131 : Tree :=
  (ask 138 (leaf 7) (leaf 5))

def part4_132 : Tree :=
  (ask 96 (leaf 7) (ask 11 (leaf 7) (leaf 5)))

def part4_133 : Tree :=
  (ask 4 (ask 6 (ask 33 (ask 65 (leaf 7) part4_130) (ask 103 (leaf 7) part4_131)) (ask 26 (leaf 7) (ask 61 (leaf 7) part4_132))) (ask 44 (leaf 7) (ask 79 (leaf 7) (ask 114 (leaf 7) part4_50))))

def part4_134 : Tree :=
  (ask 152 (leaf 7) (leaf 5))

def part4_135 : Tree :=
  (ask 170 (leaf 7) (leaf 5))

def part4_136 : Tree :=
  (ask 30 (ask 12 (ask 17 (ask 22 part4_133 (leaf 7)) (leaf 7)) (ask 82 (leaf 7) (ask 117 (leaf 7) part4_134))) (ask 65 (ask 40 (leaf 7) (ask 75 (leaf 7) part4_64)) (ask 100 (ask 135 (leaf 7) part4_135) (ask 135 part4_135 (leaf 5)))))

def part4_137 : Tree :=
  (ask 128 (leaf 7) (leaf 5))

def part4_138 : Tree :=
  (ask 33 (ask 30 (ask 58 (leaf 7) (ask 93 (leaf 7) part4_137)) (ask 40 (leaf 7) (ask 65 (leaf 7) (leaf 5)))) (ask 58 (ask 93 (leaf 7) (ask 128 (leaf 7) (leaf 5))) (ask 93 (ask 128 (leaf 7) (leaf 5)) (leaf 5))))

def part4_139 : Tree :=
  (ask 23 (ask 40 (ask 44 (leaf 7) (ask 79 (leaf 7) part4_54)) (ask 75 (leaf 7) (ask 110 (leaf 7) (leaf 5)))) (ask 58 (leaf 7) (ask 93 (leaf 7) (leaf 5))))

def part4_140 : Tree :=
  (ask 44 (ask 79 (leaf 7) (ask 89 (leaf 7) (leaf 5))) (ask 89 (ask 79 (leaf 7) (leaf 5)) (leaf 5)))

def part4_141 : Tree :=
  (ask 19 (ask 23 (ask 30 (leaf 7) (ask 65 (leaf 7) (leaf 5))) (ask 58 (leaf 7) (leaf 5))) (ask 54 (leaf 7) (leaf 5)))

def part4_142 : Tree :=
  (ask 37 (leaf 7) (leaf 5))

def part4_143 : Tree :=
  (ask 11 (ask 31 (ask 36 (ask 12 part4_141 part4_142) (leaf 7)) (leaf 7)) (leaf 7))

def part4_144 : Tree :=
  (ask 107 (leaf 7) (ask 77 (leaf 7) (ask 20 (leaf 5) (leaf 3))))

def part4_145 : Tree :=
  (ask 72 (ask 107 (leaf 7) (leaf 5)) (leaf 5))

def part4_146 : Tree :=
  (ask 19 (ask 30 (ask 26 (leaf 7) (ask 61 (leaf 7) (leaf 5))) (ask 65 (leaf 7) (leaf 5))) (ask 54 (leaf 7) (leaf 5)))

def part4_147 : Tree :=
  (ask 22 (ask 27 (ask 32 (ask 23 part4_146 part4_6) (leaf 7)) (leaf 7)) (leaf 7))

def part4_148 : Tree :=
  (ask 47 (leaf 7) (leaf 5))

def part4_149 : Tree :=
  (ask 166 (leaf 7) (ask 4 (leaf 5) (leaf 3)))

def part4_150 : Tree :=
  (ask 16 (ask 47 (ask 19 (ask 23 part4_136 part4_138) (ask 54 part4_139 part4_140)) (ask 152 (ask 6 part4_143 (leaf 7)) (ask 37 part4_144 part4_145))) (ask 121 (ask 12 (ask 17 part4_147 (leaf 7)) (ask 37 (leaf 7) part4_148)) (ask 26 (ask 61 (leaf 7) part4_149) (ask 61 part4_10 (leaf 5)))))

def part4_151 : Tree :=
  (ask 59 (leaf 7) (ask 94 (leaf 7) (leaf 5)))

def part4_152 : Tree :=
  (ask 86 (leaf 7) (leaf 5))

def part4_153 : Tree :=
  (ask 10 (ask 17 (ask 16 (ask 24 (leaf 7) part4_151) (ask 51 (leaf 7) part4_152)) (ask 37 (leaf 7) (ask 52 (leaf 7) (leaf 5)))) (ask 30 (leaf 7) (ask 65 (leaf 7) (leaf 5))))

def part4_154 : Tree :=
  (ask 128 (leaf 7) (ask 11 (leaf 5) (leaf 3)))

def part4_155 : Tree :=
  (ask 23 (leaf 7) (ask 128 (leaf 7) (ask 11 (leaf 5) (leaf 3))))

def part4_156 : Tree :=
  (ask 23 (ask 93 (leaf 7) (leaf 5)) (leaf 5))

def part4_157 : Tree :=
  (ask 86 (ask 23 (leaf 7) (leaf 5)) (ask 4 (leaf 3) (leaf 2)))

def part4_158 : Tree :=
  (ask 133 (ask 98 (ask 23 (ask 3 part4_153 (leaf 7)) (ask 203 (leaf 7) part4_154)) (ask 44 (ask 58 part4_155 part4_156) (ask 149 part4_157 (leaf 3)))) (ask 58 (ask 163 (ask 23 (leaf 7) part4_154) (ask 23 part4_52 (leaf 5))) (ask 23 (ask 93 part4_137 (leaf 5)) (leaf 5))))

def part4_159 : Tree :=
  (ask 23 (ask 19 (ask 30 (leaf 7) (ask 65 (leaf 7) (leaf 5))) (ask 54 (leaf 7) (leaf 5))) (ask 93 (leaf 7) (leaf 5)))

def part4_160 : Tree :=
  (ask 11 (ask 31 (ask 36 (ask 12 part4_159 part4_148) (leaf 7)) (leaf 7)) (leaf 7))

def part4_161 : Tree :=
  (ask 131 (leaf 7) (ask 17 (leaf 5) (leaf 3)))

def part4_162 : Tree :=
  (ask 198 (leaf 7) (ask 6 (leaf 5) (leaf 3)))

def part4_163 : Tree :=
  (ask 23 (leaf 7) (leaf 5))

def part4_164 : Tree :=
  (ask 58 (ask 33 (ask 26 (ask 6 part4_160 (leaf 7)) (ask 86 (leaf 7) part4_161)) (ask 23 (ask 93 (leaf 7) part4_162) (ask 93 part4_137 (leaf 5)))) (ask 98 (ask 168 (ask 203 (leaf 7) part4_163) (ask 23 part4_6 (leaf 5))) (ask 23 (ask 33 part4_5 (leaf 5)) (leaf 5))))

def part4_165 : Tree :=
  (ask 23 (ask 58 (ask 98 (ask 93 (leaf 7) part4_6) (ask 33 part4_5 (leaf 5))) (ask 33 (ask 68 part4_52 (leaf 5)) (leaf 5))) (ask 33 (ask 58 (ask 68 part4_52 (leaf 5)) (leaf 5)) (leaf 5)))

def part4_166 : Tree :=
  (ask 106 (leaf 7) (ask 6 (leaf 7) (leaf 5)))

def part4_167 : Tree :=
  (ask 4 (ask 16 (ask 40 (ask 43 (leaf 7) part4_34) (ask 75 (leaf 7) part4_64)) (ask 36 (leaf 7) (ask 71 (leaf 7) part4_166))) (ask 29 (leaf 7) (ask 64 (leaf 7) (ask 134 (leaf 7) part4_50))))

def part4_168 : Tree :=
  (ask 127 (leaf 7) (leaf 5))

def part4_169 : Tree :=
  (ask 166 (leaf 7) (leaf 5))

def part4_170 : Tree :=
  (ask 26 (ask 22 (ask 17 (ask 27 part4_167 (leaf 7)) (leaf 7)) (ask 57 (leaf 7) (ask 92 (leaf 7) part4_168))) (ask 61 (ask 36 (leaf 7) (ask 71 (leaf 7) part4_79)) (ask 96 (ask 131 (leaf 7) part4_169) (ask 131 part4_169 (leaf 5)))))

def part4_171 : Tree :=
  (ask 124 (leaf 7) (leaf 5))

def part4_172 : Tree :=
  (ask 29 (ask 26 (ask 54 (leaf 7) (ask 89 (leaf 7) part4_171)) (ask 36 (leaf 7) (ask 61 (leaf 7) (leaf 5)))) (ask 54 (ask 64 (leaf 7) (ask 134 (leaf 7) (leaf 5))) (ask 89 (ask 124 (leaf 7) (leaf 5)) (leaf 5))))

def part4_173 : Tree :=
  (ask 19 (ask 36 (ask 40 (leaf 7) (ask 75 (leaf 7) part4_64)) (ask 71 (leaf 7) (ask 106 (leaf 7) (leaf 5)))) (ask 54 (leaf 7) (ask 89 (leaf 7) (leaf 5))))

def part4_174 : Tree :=
  (ask 40 (ask 75 (leaf 7) (ask 85 (leaf 7) (leaf 5))) (ask 85 (ask 75 (leaf 7) (leaf 5)) (leaf 5)))

def part4_175 : Tree :=
  (ask 15 (ask 26 (ask 22 (leaf 7) (ask 57 (leaf 7) (leaf 5))) (ask 61 (leaf 7) (leaf 5))) (ask 50 (leaf 7) (leaf 5)))

def part4_176 : Tree :=
  (ask 29 (leaf 7) (leaf 5))

def part4_177 : Tree :=
  (ask 13 (ask 18 (ask 23 (ask 19 part4_175 part4_176) (leaf 7)) (leaf 7)) (leaf 7))

def part4_178 : Tree :=
  (ask 57 (leaf 7) (ask 162 (leaf 7) (ask 6 (leaf 5) (leaf 3))))

def part4_179 : Tree :=
  (ask 57 (ask 92 (leaf 7) (leaf 5)) (leaf 5))

def part4_180 : Tree :=
  (ask 19 (ask 36 (ask 43 (leaf 7) (ask 78 (leaf 7) (leaf 5))) (ask 71 (leaf 7) (leaf 5))) (ask 54 (leaf 7) (leaf 5)))

def part4_181 : Tree :=
  (ask 40 (leaf 7) (leaf 5))

def part4_182 : Tree :=
  (ask 27 (ask 32 (ask 37 (ask 15 part4_180 part4_181) (leaf 7)) (leaf 7)) (leaf 7))

def part4_183 : Tree :=
  (ask 173 (leaf 7) (ask 11 (leaf 5) (leaf 3)))

def part4_184 : Tree :=
  (ask 8 (ask 12 (ask 15 (ask 19 part4_170 part4_172) (ask 50 part4_173 part4_174)) (ask 117 (ask 3 part4_177 (leaf 7)) (ask 22 part4_178 part4_179))) (ask 113 (ask 12 (ask 17 part4_182 (leaf 7)) (ask 22 (leaf 7) part4_148)) (ask 138 (ask 68 (leaf 7) part4_183) (ask 68 part4_77 (leaf 5)))))

def part4_185 : Tree :=
  (ask 66 (leaf 7) (ask 101 (leaf 7) (leaf 5)))

def part4_186 : Tree :=
  (ask 89 (leaf 7) (leaf 5))

def part4_187 : Tree :=
  (ask 3 (ask 10 (ask 19 (ask 31 (leaf 7) part4_185) (ask 54 (leaf 7) part4_186)) (ask 40 (leaf 7) (ask 45 (leaf 7) (leaf 5)))) (ask 68 (leaf 7) (ask 103 (leaf 7) (leaf 5))))

def part4_188 : Tree :=
  (ask 117 (leaf 7) (ask 3 (leaf 5) (leaf 3)))

def part4_189 : Tree :=
  (ask 54 (leaf 7) (ask 24 (leaf 7) (ask 6 (leaf 5) (leaf 3))))

def part4_190 : Tree :=
  (ask 24 (ask 54 (leaf 7) (leaf 5)) (leaf 5))

def part4_191 : Tree :=
  (ask 54 (leaf 7) (ask 159 (leaf 7) (ask 6 (leaf 5) (leaf 3))))

def part4_192 : Tree :=
  (ask 12 (ask 54 (leaf 7) (leaf 3)) (leaf 3))

def part4_193 : Tree :=
  (ask 159 (leaf 7) (ask 3 (leaf 5) (leaf 3)))

def part4_194 : Tree :=
  (ask 54 (leaf 7) (leaf 5))

def part4_195 : Tree :=
  (ask 119 (ask 84 (ask 12 (ask 17 part4_187 (leaf 7)) (ask 42 (leaf 7) part4_188)) (ask 3 (ask 19 part4_189 part4_190) (ask 138 part4_191 part4_192))) (ask 89 (ask 194 (ask 54 (leaf 7) part4_193) (ask 19 part4_194 (leaf 5))) (ask 19 (ask 54 part4_171 (leaf 5)) (leaf 5))))

def part4_196 : Tree :=
  (ask 94 (leaf 7) (leaf 5))

def part4_197 : Tree :=
  (ask 3 (ask 17 (ask 24 (ask 36 (leaf 7) part4_76) (ask 59 (leaf 7) part4_196)) (ask 22 (leaf 7) (ask 52 (leaf 7) (leaf 5)))) (ask 8 (leaf 7) (ask 43 (leaf 7) (leaf 5))))

def part4_198 : Tree :=
  (ask 78 (leaf 7) (ask 48 (leaf 7) (ask 12 (leaf 5) (leaf 3))))

def part4_199 : Tree :=
  (ask 13 (ask 43 (leaf 7) (leaf 5)) (leaf 5))

def part4_200 : Tree :=
  (ask 78 (leaf 7) (ask 183 (leaf 7) (ask 12 (leaf 5) (leaf 3))))

def part4_201 : Tree :=
  (ask 15 (ask 57 (leaf 7) (leaf 3)) (leaf 3))

def part4_202 : Tree :=
  (ask 183 (leaf 7) (ask 6 (leaf 5) (leaf 3)))

def part4_203 : Tree :=
  (ask 78 (leaf 7) (leaf 5))

def part4_204 : Tree :=
  (ask 98 (ask 63 (ask 15 (ask 10 part4_197 (leaf 7)) (ask 105 (leaf 7) part4_122)) (ask 6 (ask 8 part4_198 part4_199) (ask 36 part4_200 part4_201))) (ask 8 (ask 113 (ask 78 (leaf 7) part4_202) (ask 43 part4_203 (leaf 5))) (ask 43 (ask 78 part4_91 (leaf 5)) (leaf 5))))

def part4_205 : Tree :=
  (ask 49 (leaf 7) (ask 119 (leaf 7) (leaf 5)))

def part4_206 : Tree :=
  (ask 189 (ask 133 (leaf 7) (leaf 5)) (ask 11 (leaf 3) (leaf 2)))

def part4_207 : Tree :=
  (ask 133 (leaf 7) (leaf 5))

def part4_208 : Tree :=
  (ask 63 (ask 49 (leaf 7) (leaf 5)) (ask 6 (leaf 5) (leaf 3)))

def part4_209 : Tree :=
  (ask 36 (leaf 5) (leaf 3))

def part4_210 : Tree :=
  (ask 49 (leaf 7) (leaf 5))

def part4_211 : Tree :=
  (ask 6 (leaf 5) (leaf 3))

def part4_212 : Tree :=
  (ask 42 (ask 84 (ask 98 (ask 63 part4_205 part4_206) (ask 63 part4_207 (leaf 5))) (ask 119 (ask 105 part4_208 (leaf 3)) (ask 6 (leaf 5) part4_209))) (ask 147 (ask 105 (ask 63 part4_210 part4_211) (leaf 3)) (leaf 3)))

def part4_213 : Tree :=
  (ask 15 (ask 19 (ask 26 (leaf 7) (ask 61 (leaf 7) (leaf 5))) (ask 54 (leaf 7) (leaf 5))) (ask 50 (leaf 7) (leaf 5)))

def part4_214 : Tree :=
  (ask 22 (leaf 7) (leaf 5))

def part4_215 : Tree :=
  (ask 13 (ask 18 (ask 23 (ask 12 part4_213 part4_214) (leaf 7)) (leaf 7)) (leaf 7))

def part4_216 : Tree :=
  (ask 43 (leaf 7) (leaf 5))

def part4_217 : Tree :=
  (ask 84 (leaf 7) (leaf 5))

def part4_218 : Tree :=
  (ask 33 (ask 99 (ask 8 (ask 3 part4_215 (leaf 7)) (ask 68 (leaf 7) part4_216)) (ask 19 (ask 54 (leaf 7) part4_193) (ask 54 part4_186 (leaf 5)))) (ask 99 (ask 43 (ask 78 (leaf 7) part4_202) (ask 8 part4_203 (leaf 5))) (ask 42 (ask 63 part4_217 part4_211) (leaf 3))))

def part4_219 : Tree :=
  (ask 8 (leaf 7) (leaf 5))

def part4_220 : Tree :=
  (ask 3 (leaf 5) (leaf 3))

def part4_221 : Tree :=
  (ask 84 (ask 189 (ask 19 (ask 33 (leaf 7) part4_219) (ask 64 (leaf 7) part4_59)) (ask 19 (ask 29 (leaf 7) (leaf 5)) (leaf 5))) (ask 19 (ask 64 (ask 54 (leaf 7) part4_220) (leaf 5)) (leaf 5)))

def part4_222 : Tree :=
  (ask 19 (leaf 7) (leaf 5))

def part4_223 : Tree :=
  (ask 84 (ask 189 (ask 8 (ask 29 (leaf 7) part4_222) (ask 33 (leaf 7) (leaf 5))) (ask 19 (ask 29 (leaf 7) (leaf 5)) (leaf 5))) (ask 29 (ask 19 (ask 54 (leaf 7) part4_220) (leaf 5)) (leaf 5)))

def part4_224 : Tree :=
  (ask 19 (ask 29 (ask 54 (ask 64 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5)) (leaf 5))

def part4_225 : Tree :=
  (ask 9 (ask 8 (ask 12 (ask 16 part4_75 part4_99) (ask 57 part4_118 part4_129)) (ask 63 (ask 68 part4_150 part4_158) (ask 133 part4_164 part4_165))) (ask 154 (ask 33 (ask 99 part4_184 part4_195) (ask 99 part4_204 part4_212)) (ask 119 (ask 49 part4_218 part4_221) (ask 49 part4_223 part4_224))))

def part4_226 : Tree :=
  (ask 103 (leaf 7) (ask 138 (leaf 7) (leaf 5)))

def part4_227 : Tree :=
  (ask 96 (leaf 7) (ask 6 (leaf 7) (leaf 5)))

def part4_228 : Tree :=
  (ask 4 (ask 16 (ask 22 (ask 68 (leaf 7) part4_226) (ask 57 (leaf 7) part4_29)) (ask 26 (leaf 7) (ask 61 (leaf 7) part4_227))) (ask 54 (leaf 7) (ask 89 (leaf 7) (ask 124 (leaf 7) part4_50))))

def part4_229 : Tree :=
  (ask 120 (leaf 7) (leaf 5))

def part4_230 : Tree :=
  (ask 173 (leaf 7) (leaf 5))

def part4_231 : Tree :=
  (ask 33 (ask 15 (ask 10 (ask 20 part4_228 (leaf 7)) (leaf 7)) (ask 50 (leaf 7) (ask 85 (leaf 7) part4_229))) (ask 68 (ask 43 (leaf 7) (ask 78 (leaf 7) part4_91)) (ask 103 (ask 138 (leaf 7) part4_230) (ask 138 part4_230 (leaf 5)))))

def part4_232 : Tree :=
  (ask 141 (leaf 7) (leaf 5))

def part4_233 : Tree :=
  (ask 26 (ask 43 (ask 71 (leaf 7) (ask 106 (leaf 7) part4_232)) (ask 33 (leaf 7) (ask 78 (leaf 7) (leaf 5)))) (ask 71 (ask 61 (leaf 7) (ask 96 (leaf 7) (leaf 5))) (ask 106 (ask 141 (leaf 7) (leaf 5)) (leaf 5))))

def part4_234 : Tree :=
  (ask 22 (ask 26 (ask 33 (leaf 7) (ask 68 (leaf 7) part4_77)) (ask 61 (leaf 7) (ask 96 (leaf 7) (leaf 5)))) (ask 57 (leaf 7) (ask 92 (leaf 7) (leaf 5))))

def part4_235 : Tree :=
  (ask 22 (ask 57 (leaf 7) (ask 117 (leaf 7) (leaf 5))) (ask 117 (ask 57 (leaf 7) (leaf 5)) (leaf 5)))

def part4_236 : Tree :=
  (ask 26 (ask 43 (ask 54 (leaf 7) (ask 89 (leaf 7) (leaf 5))) (ask 78 (leaf 7) (leaf 5))) (ask 61 (leaf 7) (leaf 5)))

def part4_237 : Tree :=
  (ask 12 (leaf 7) (leaf 5))

def part4_238 : Tree :=
  (ask 20 (ask 25 (ask 65 (ask 22 part4_236 part4_237) (leaf 7)) (leaf 7)) (leaf 7))

def part4_239 : Tree :=
  (ask 89 (leaf 7) (ask 194 (leaf 7) (ask 11 (leaf 5) (leaf 3))))

def part4_240 : Tree :=
  (ask 89 (ask 124 (leaf 7) (leaf 5)) (leaf 5))

def part4_241 : Tree :=
  (ask 29 (ask 26 (ask 43 (leaf 7) (ask 78 (leaf 7) (leaf 5))) (ask 61 (leaf 7) (leaf 5))) (ask 54 (leaf 7) (leaf 5)))

def part4_242 : Tree :=
  (ask 20 (ask 25 (ask 65 (ask 12 part4_241 part4_214) (leaf 7)) (leaf 7)) (leaf 7))

def part4_243 : Tree :=
  (ask 64 (leaf 7) (ask 169 (leaf 7) (ask 13 (leaf 5) (leaf 3))))

def part4_244 : Tree :=
  (ask 64 (ask 99 (leaf 7) (leaf 5)) (leaf 5))

def part4_245 : Tree :=
  (ask 99 (leaf 7) (ask 54 (leaf 7) (leaf 5)))

def part4_246 : Tree :=
  (ask 54 (ask 89 (leaf 7) (leaf 5)) (leaf 5))

def part4_247 : Tree :=
  (ask 64 (ask 89 (leaf 7) (leaf 5)) (leaf 5))

def part4_248 : Tree :=
  (ask 19 (ask 29 (ask 12 (ask 36 part4_231 part4_233) (ask 82 part4_234 part4_235)) (ask 134 (ask 10 part4_238 (leaf 7)) (ask 54 part4_239 part4_240))) (ask 119 (ask 124 (ask 10 part4_242 (leaf 7)) (ask 29 part4_243 part4_244)) (ask 29 (ask 64 part4_245 part4_246) (ask 54 part4_247 (leaf 5)))))

def part4_249 : Tree :=
  (ask 3 (ask 17 (ask 24 (ask 31 (leaf 7) part4_185) (ask 59 (leaf 7) part4_196)) (ask 22 (leaf 7) (ask 52 (leaf 7) (leaf 5)))) (ask 43 (leaf 7) (ask 78 (leaf 7) (leaf 5))))

def part4_250 : Tree :=
  (ask 197 (leaf 7) (ask 77 (leaf 7) (ask 11 (leaf 5) (leaf 3))))

def part4_251 : Tree :=
  (ask 57 (ask 127 (leaf 7) (leaf 5)) (leaf 5))

def part4_252 : Tree :=
  (ask 134 (leaf 7) (ask 119 (leaf 7) (ask 11 (leaf 5) (leaf 3))))

def part4_253 : Tree :=
  (ask 99 (ask 134 (leaf 7) (leaf 5)) (leaf 5))

def part4_254 : Tree :=
  (ask 77 (ask 49 (leaf 7) (leaf 5)) (ask 23 (leaf 5) (leaf 3)))

def part4_255 : Tree :=
  (ask 42 (leaf 7) (ask 77 (leaf 7) (leaf 5)))

def part4_256 : Tree :=
  (ask 134 (leaf 7) (ask 17 (leaf 5) (leaf 3)))

def part4_257 : Tree :=
  (ask 112 (ask 29 (ask 92 (ask 10 part4_249 (leaf 7)) (ask 22 part4_250 part4_251)) (ask 92 (ask 64 part4_252 part4_253) (ask 56 part4_254 (leaf 3)))) (ask 22 (ask 127 (ask 29 part4_255 part4_256) (ask 57 part4_29 (leaf 5))) (ask 57 (ask 92 part4_168 (leaf 5)) (leaf 5))))

def part4_258 : Tree :=
  (ask 12 (ask 19 (ask 31 (leaf 7) (ask 66 (leaf 7) (leaf 5))) (ask 54 (leaf 7) (leaf 5))) (ask 52 (leaf 7) (leaf 5)))

def part4_259 : Tree :=
  (ask 20 (ask 25 (ask 65 (ask 3 part4_258 part4_6) (leaf 7)) (leaf 7)) (leaf 7))

def part4_260 : Tree :=
  (ask 59 (leaf 7) (ask 164 (leaf 7) (ask 11 (leaf 5) (leaf 3))))

def part4_261 : Tree :=
  (ask 59 (ask 94 (leaf 7) (leaf 5)) (leaf 5))

def part4_262 : Tree :=
  (ask 68 (leaf 7) (ask 173 (leaf 7) (ask 11 (leaf 5) (leaf 3))))

def part4_263 : Tree :=
  (ask 68 (ask 103 (leaf 7) (leaf 5)) (leaf 5))

def part4_264 : Tree :=
  (ask 98 (ask 49 (leaf 7) (leaf 5)) (ask 26 (leaf 5) (ask 4 (leaf 3) (leaf 2))))

def part4_265 : Tree :=
  (ask 24 (leaf 7) (ask 19 (leaf 7) (leaf 5)))

def part4_266 : Tree :=
  (ask 68 (leaf 7) (ask 29 (leaf 5) (leaf 3)))

def part4_267 : Tree :=
  (ask 38 (leaf 7) (leaf 5))

def part4_268 : Tree :=
  (ask 133 (ask 38 (ask 89 (ask 15 part4_259 (leaf 7)) (ask 24 part4_260 part4_261)) (ask 194 (ask 33 part4_262 part4_263) (ask 77 part4_264 (leaf 3)))) (ask 63 (ask 168 (ask 38 part4_265 part4_266) (ask 3 part4_6 (leaf 5))) (ask 3 (ask 33 part4_267 (leaf 5)) (leaf 5))))

def part4_269 : Tree :=
  (ask 47 (ask 33 (leaf 7) (ask 68 (leaf 7) (leaf 5))) (ask 182 (leaf 7) (ask 23 (leaf 5) (leaf 3))))

def part4_270 : Tree :=
  (ask 33 (ask 68 (leaf 7) (leaf 5)) (leaf 5))

def part4_271 : Tree :=
  (ask 89 (ask 47 (ask 33 (leaf 7) (leaf 5)) (ask 11 (leaf 5) (leaf 3))) (leaf 3))

def part4_272 : Tree :=
  (ask 29 (leaf 5) (ask 44 (leaf 5) (leaf 3)))

def part4_273 : Tree :=
  (ask 47 (ask 33 (leaf 7) (leaf 5)) (ask 11 (leaf 5) (leaf 3)))

def part4_274 : Tree :=
  (ask 47 (ask 19 (ask 33 (leaf 7) (leaf 5)) (leaf 5)) (ask 11 (leaf 5) (leaf 3)))

def part4_275 : Tree :=
  (ask 77 (leaf 7) (leaf 3))

def part4_276 : Tree :=
  (ask 68 (leaf 7) (leaf 3))

def part4_277 : Tree :=
  (ask 119 (ask 31 (ask 77 (ask 63 part4_269 part4_270) (ask 12 part4_271 part4_272)) (ask 136 (ask 94 part4_273 (leaf 7)) (leaf 7))) (ask 56 (ask 26 (ask 10 part4_274 (leaf 7)) (ask 35 part4_275 (leaf 3))) (ask 26 (ask 47 part4_276 (leaf 3)) (leaf 3))))

def part4_278 : Tree :=
  (ask 26 (ask 29 (ask 33 (leaf 7) (ask 68 (leaf 7) (leaf 5))) (ask 64 (leaf 7) (leaf 5))) (ask 61 (leaf 7) (leaf 5)))

def part4_279 : Tree :=
  (ask 20 (ask 25 (ask 65 (ask 22 part4_278 part4_237) (leaf 7)) (leaf 7)) (leaf 7))

def part4_280 : Tree :=
  (ask 64 (leaf 7) (ask 54 (leaf 7) (leaf 5)))

def part4_281 : Tree :=
  (ask 54 (ask 64 (leaf 7) (leaf 5)) (leaf 5))

def part4_282 : Tree :=
  (ask 22 (leaf 7) (ask 92 (leaf 7) (leaf 5)))

def part4_283 : Tree :=
  (ask 47 (leaf 7) (leaf 3))

def part4_284 : Tree :=
  (ask 8 (ask 47 (ask 19 (ask 10 part4_279 (leaf 7)) (ask 29 part4_280 part4_281)) (ask 57 (ask 29 part4_282 part4_256) (ask 22 part4_29 (leaf 5)))) (ask 17 (ask 63 (ask 38 part4_265 part4_266) (ask 3 part4_6 (leaf 5))) (ask 119 (ask 24 part4_273 (leaf 7)) (ask 26 part4_283 (leaf 3)))))

def part4_285 : Tree :=
  (ask 19 (leaf 7) (ask 54 (leaf 7) (leaf 5)))

def part4_286 : Tree :=
  (ask 8 (leaf 5) (leaf 3))

def part4_287 : Tree :=
  (ask 77 (ask 182 (ask 12 (ask 8 part4_285 part4_6) (ask 57 (leaf 7) part4_220)) (ask 12 (ask 22 (leaf 7) (leaf 5)) (leaf 5))) (ask 12 (ask 57 (ask 47 (leaf 7) part4_286) (leaf 5)) (leaf 5)))

def part4_288 : Tree :=
  (ask 77 (ask 182 (ask 8 (ask 12 part4_285 part4_214) (ask 33 (leaf 7) (leaf 5))) (ask 12 (ask 22 (leaf 7) (leaf 5)) (leaf 5))) (ask 22 (ask 12 (ask 47 (leaf 7) part4_286) (leaf 5)) (leaf 5)))

def part4_289 : Tree :=
  (ask 12 (ask 22 (ask 47 (ask 57 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5)) (leaf 5))

def part4_290 : Tree :=
  (ask 10 (ask 12 (ask 19 (leaf 7) (ask 54 (leaf 7) (leaf 5))) (ask 22 (leaf 7) (leaf 5))) (ask 40 (leaf 7) (leaf 5)))

def part4_291 : Tree :=
  (ask 6 (ask 11 (ask 51 (ask 8 part4_290 part4_6) (leaf 7)) (leaf 7)) (leaf 7))

def part4_292 : Tree :=
  (ask 24 (ask 29 (leaf 7) (ask 134 (leaf 7) (ask 8 (leaf 5) (leaf 3)))) (ask 59 (ask 29 (leaf 7) (leaf 5)) (leaf 5)))

def part4_293 : Tree :=
  (ask 54 (ask 40 (leaf 7) (ask 75 (leaf 7) (leaf 5))) (ask 24 (leaf 7) (ask 45 (leaf 5) (leaf 3))))

def part4_294 : Tree :=
  (ask 10 (ask 40 (leaf 7) (leaf 5)) (leaf 5))

def part4_295 : Tree :=
  (ask 29 (ask 22 (leaf 7) (ask 12 (leaf 7) (leaf 5))) (ask 89 (leaf 7) (ask 32 (leaf 5) (leaf 3))))

def part4_296 : Tree :=
  (ask 12 (ask 22 (leaf 7) (leaf 5)) (leaf 5))

def part4_297 : Tree :=
  (ask 48 (ask 47 (ask 15 (leaf 7) (leaf 5)) (ask 29 (leaf 5) (leaf 3))) (leaf 7))

def part4_298 : Tree :=
  (ask 8 (ask 26 (leaf 7) (leaf 3)) (leaf 3))

def part4_299 : Tree :=
  (ask 12 (ask 19 (ask 15 (ask 33 (leaf 7) part4_5) (ask 50 (leaf 7) (leaf 5))) (ask 54 (leaf 7) (leaf 5))) (ask 57 (leaf 7) (ask 9 (leaf 5) (leaf 3))))

def part4_300 : Tree :=
  (ask 12 (ask 15 (leaf 7) (leaf 3)) (leaf 3))

def part4_301 : Tree :=
  (ask 33 (ask 26 (leaf 7) (leaf 3)) (ask 9 (leaf 5) (leaf 3)))

def part4_302 : Tree :=
  (ask 33 (leaf 7) (ask 9 (leaf 5) (leaf 3)))

def part4_303 : Tree :=
  (ask 3 (ask 17 (ask 15 (ask 89 part4_291 part4_292) (ask 80 part4_293 part4_294)) (ask 20 (ask 42 part4_295 part4_296) (ask 119 part4_297 part4_298))) (ask 31 (ask 8 (ask 36 part4_299 part4_300) (ask 103 part4_301 (leaf 5))) (ask 63 (leaf 7) (ask 168 (leaf 7) part4_302))))

def part4_304 : Tree :=
  (ask 15 (ask 19 (leaf 7) (ask 54 (leaf 7) (leaf 5))) (ask 50 (leaf 7) (leaf 5)))

def part4_305 : Tree :=
  (ask 4 (leaf 5) (leaf 2))

def part4_306 : Tree :=
  (ask 77 (ask 182 (ask 12 (ask 8 part4_304 part4_6) (ask 57 (leaf 7) part4_220)) (ask 47 (ask 22 (leaf 7) part4_305) (leaf 5))) (ask 12 (ask 57 (ask 47 (leaf 7) part4_286) (leaf 5)) (leaf 5)))

def part4_307 : Tree :=
  (ask 38 (leaf 7) (ask 4 (leaf 5) (leaf 2)))

def part4_308 : Tree :=
  (ask 10 (leaf 7) (leaf 2))

def part4_309 : Tree :=
  (ask 12 (leaf 7) (ask 4 (leaf 5) (leaf 2)))

def part4_310 : Tree :=
  (ask 4 (leaf 3) (leaf 2))

def part4_311 : Tree :=
  (ask 191 (ask 17 (ask 56 (ask 8 part4_290 part4_307) (ask 8 part4_308 (leaf 2))) (ask 77 (ask 42 (leaf 7) part4_309) (ask 12 part4_214 (leaf 5)))) (ask 182 (leaf 7) (ask 9 (ask 8 part4_237 part4_310) (leaf 7))))

def part4_312 : Tree :=
  (ask 42 (leaf 7) (ask 23 (ask 65 (ask 36 part4_237 part4_310) (leaf 7)) (leaf 7)))

def part4_313 : Tree :=
  (ask 15 (ask 26 (leaf 7) (ask 61 (leaf 7) (leaf 5))) (ask 50 (leaf 7) (leaf 5)))

def part4_314 : Tree :=
  (ask 11 (leaf 5) (leaf 3))

def part4_315 : Tree :=
  (ask 9 (ask 42 (ask 8 (ask 12 part4_313 part4_214) (ask 68 (leaf 7) part4_314)) (ask 12 (ask 22 (leaf 7) (leaf 5)) (leaf 5))) (ask 42 (leaf 7) (ask 147 (leaf 7) (ask 12 (leaf 7) part4_220))))

def part4_316 : Tree :=
  (ask 42 (leaf 7) (ask 112 (leaf 7) (ask 182 (leaf 7) (ask 12 (leaf 7) part4_305))))

def part4_317 : Tree :=
  (ask 23 (ask 65 (ask 51 (ask 12 part4_176 (leaf 5)) (leaf 7)) (leaf 7)) (leaf 7))

def part4_318 : Tree :=
  (ask 30 (ask 147 (ask 8 (ask 47 part4_248 part4_257) (ask 17 part4_268 part4_277)) (ask 112 (ask 42 part4_284 part4_287) (ask 42 part4_288 part4_289))) (ask 121 (ask 16 (ask 112 part4_303 part4_306) (ask 51 part4_311 part4_312)) (ask 79 (ask 184 part4_315 part4_316) (ask 16 part4_317 (leaf 7)))))

def part4_319 : Tree :=
  (ask 96 (leaf 7) (ask 131 (leaf 7) (leaf 5)))

def part4_320 : Tree :=
  (ask 108 (leaf 7) (leaf 5))

def part4_321 : Tree :=
  (ask 124 (leaf 7) (ask 9 (leaf 7) (leaf 5)))

def part4_322 : Tree :=
  (ask 2 (ask 4 (ask 38 (ask 61 (leaf 7) part4_319) (ask 73 (leaf 7) part4_320)) (ask 54 (leaf 7) (ask 89 (leaf 7) part4_321))) (ask 47 (leaf 7) (ask 82 (leaf 7) (ask 117 (leaf 7) part4_214))))

def part4_323 : Tree :=
  (ask 115 (leaf 7) (leaf 5))

def part4_324 : Tree :=
  (ask 33 (ask 10 (ask 15 (ask 20 part4_322 (leaf 7)) (leaf 7)) (ask 45 (leaf 7) (ask 80 (leaf 7) part4_323))) (ask 68 (ask 38 (leaf 7) (ask 73 (leaf 7) part4_320)) (ask 103 (ask 138 (leaf 7) part4_230) (ask 138 part4_230 (leaf 5)))))

def part4_325 : Tree :=
  (ask 131 (leaf 7) (leaf 5))

def part4_326 : Tree :=
  (ask 66 (ask 33 (ask 61 (leaf 7) (ask 96 (leaf 7) part4_325)) (ask 38 (leaf 7) (ask 68 (leaf 7) (leaf 5)))) (ask 61 (ask 96 (leaf 7) (ask 131 (leaf 7) (leaf 5))) (ask 96 (ask 131 (leaf 7) (leaf 5)) (leaf 5))))

def part4_327 : Tree :=
  (ask 26 (ask 38 (ask 54 (leaf 7) (ask 89 (leaf 7) part4_171)) (ask 73 (leaf 7) (ask 108 (leaf 7) (leaf 5)))) (ask 61 (leaf 7) (ask 96 (leaf 7) (leaf 5))))

def part4_328 : Tree :=
  (ask 54 (ask 89 (leaf 7) (ask 94 (leaf 7) (leaf 5))) (ask 94 (ask 89 (leaf 7) (leaf 5)) (leaf 5)))

def part4_329 : Tree :=
  (ask 24 (ask 33 (ask 47 (leaf 7) (ask 82 (leaf 7) (leaf 5))) (ask 68 (leaf 7) (leaf 5))) (ask 59 (leaf 7) (leaf 5)))

def part4_330 : Tree :=
  (ask 66 (leaf 7) (leaf 5))

def part4_331 : Tree :=
  (ask 20 (ask 25 (ask 30 (ask 26 part4_329 part4_330) (leaf 7)) (leaf 7)) (leaf 7))

def part4_332 : Tree :=
  (ask 87 (leaf 7) (ask 192 (leaf 7) (ask 6 (leaf 5) (leaf 3))))

def part4_333 : Tree :=
  (ask 87 (ask 122 (leaf 7) (leaf 5)) (leaf 5))

def part4_334 : Tree :=
  (ask 24 (ask 26 (ask 38 (leaf 7) (ask 73 (leaf 7) (leaf 5))) (ask 61 (leaf 7) (leaf 5))) (ask 54 (leaf 7) (leaf 5)))

def part4_335 : Tree :=
  (ask 52 (leaf 7) (leaf 5))

def part4_336 : Tree :=
  (ask 20 (ask 25 (ask 30 (ask 12 part4_334 part4_335) (leaf 7)) (leaf 7)) (leaf 7))

def part4_337 : Tree :=
  (ask 61 (ask 96 (leaf 7) (leaf 5)) (leaf 5))

def part4_338 : Tree :=
  (ask 96 (leaf 7) (ask 66 (leaf 7) (leaf 5)))

def part4_339 : Tree :=
  (ask 66 (ask 96 (leaf 7) (leaf 5)) (leaf 5))

def part4_340 : Tree :=
  (ask 31 (ask 12 (ask 24 (ask 26 part4_324 part4_326) (ask 59 part4_327 part4_328)) (ask 117 (ask 15 part4_331 (leaf 7)) (ask 52 part4_332 part4_333))) (ask 126 (ask 136 (ask 15 part4_336 (leaf 7)) (ask 26 part4_96 part4_337)) (ask 26 (ask 61 part4_338 part4_339) (ask 61 part4_339 (leaf 5)))))

def part4_341 : Tree :=
  (ask 82 (leaf 7) (ask 117 (leaf 7) (leaf 5)))

def part4_342 : Tree :=
  (ask 24 (ask 31 (ask 38 (ask 47 (leaf 7) part4_341) (ask 73 (leaf 7) part4_320)) (ask 61 (leaf 7) (ask 66 (leaf 7) (leaf 5)))) (ask 54 (leaf 7) (ask 89 (leaf 7) (leaf 5))))

def part4_343 : Tree :=
  (ask 82 (ask 117 (leaf 7) (leaf 5)) (leaf 5))

def part4_344 : Tree :=
  (ask 77 (leaf 7) (ask 11 (leaf 5) (leaf 3)))

def part4_345 : Tree :=
  (ask 117 (leaf 7) (leaf 5))

def part4_346 : Tree :=
  (ask 42 (ask 26 (ask 12 (ask 10 part4_342 (leaf 7)) (ask 47 part4_341 part4_343)) (ask 91 (ask 47 part4_3 part4_344) (ask 61 part4_10 (leaf 5)))) (ask 12 (ask 47 (ask 26 part4_100 part4_13) (ask 82 part4_345 (leaf 5))) (ask 47 (ask 82 part4_345 (leaf 5)) (leaf 5))))

def part4_347 : Tree :=
  (ask 8 (ask 22 (ask 29 (ask 36 (leaf 7) part4_76) (ask 64 (leaf 7) part4_53)) (ask 17 (leaf 7) (ask 57 (leaf 7) (leaf 5)))) (ask 38 (leaf 7) (ask 73 (leaf 7) (leaf 5))))

def part4_348 : Tree :=
  (ask 94 (leaf 7) (ask 129 (leaf 7) (leaf 5)))

def part4_349 : Tree :=
  (ask 94 (ask 129 (leaf 7) (leaf 5)) (leaf 5))

def part4_350 : Tree :=
  (ask 17 (leaf 7) (ask 87 (leaf 7) (leaf 5)))

def part4_351 : Tree :=
  (ask 49 (leaf 7) (ask 22 (leaf 5) (leaf 3)))

def part4_352 : Tree :=
  (ask 87 (leaf 7) (leaf 5))

def part4_353 : Tree :=
  (ask 32 (leaf 7) (ask 67 (leaf 7) (leaf 5)))

def part4_354 : Tree :=
  (ask 91 (leaf 7) (ask 22 (leaf 5) (leaf 3)))

def part4_355 : Tree :=
  (ask 46 (leaf 7) (leaf 5))

def part4_356 : Tree :=
  (ask 49 (ask 91 (leaf 7) (leaf 5)) (ask 13 (leaf 5) (leaf 3)))

def part4_357 : Tree :=
  (ask 70 (leaf 7) (leaf 3))

def part4_358 : Tree :=
  (ask 31 (ask 52 (ask 24 (ask 15 part4_347 (leaf 7)) (ask 59 part4_348 part4_349)) (ask 77 (ask 94 part4_350 part4_351) (ask 17 part4_352 (leaf 5)))) (ask 4 (ask 161 (ask 46 part4_353 part4_354) (ask 11 part4_355 (leaf 5))) (ask 112 (ask 32 part4_356 (leaf 7)) (ask 49 part4_357 (leaf 3)))))

def part4_359 : Tree :=
  (ask 24 (leaf 7) (ask 59 (leaf 7) (leaf 5)))

def part4_360 : Tree :=
  (ask 4 (leaf 5) (leaf 3))

def part4_361 : Tree :=
  (ask 189 (ask 119 (ask 31 (ask 17 part4_359 part4_335) (ask 91 (leaf 7) part4_360)) (ask 24 (ask 59 (leaf 7) (leaf 5)) (leaf 5))) (ask 24 (ask 59 (ask 94 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5)))

def part4_362 : Tree :=
  (ask 33 (leaf 7) (ask 68 (leaf 7) (ask 103 (leaf 7) (leaf 5))))

def part4_363 : Tree :=
  (ask 26 (leaf 7) (ask 76 (leaf 7) (leaf 5)))

def part4_364 : Tree :=
  (ask 59 (leaf 7) (leaf 5))

def part4_365 : Tree :=
  (ask 10 (ask 17 (ask 24 (ask 41 part4_362 part4_363) (ask 34 (leaf 7) part4_364)) (ask 27 (leaf 7) (ask 62 (leaf 7) (leaf 5)))) (leaf 7))

def part4_366 : Tree :=
  (ask 34 (ask 69 (leaf 7) (ask 54 (leaf 7) (leaf 5))) (ask 54 (ask 69 (leaf 7) (leaf 5)) (leaf 5)))

def part4_367 : Tree :=
  (ask 19 (ask 68 (leaf 7) (ask 103 (leaf 7) (leaf 5))) (ask 54 (leaf 7) (leaf 5)))

def part4_368 : Tree :=
  (ask 13 (ask 34 (leaf 7) (ask 69 (leaf 7) (leaf 5))) (ask 48 (leaf 7) (leaf 5)))

def part4_369 : Tree :=
  (ask 42 (leaf 7) (ask 9 (leaf 5) (leaf 3)))

def part4_370 : Tree :=
  (ask 62 (leaf 7) (leaf 5))

def part4_371 : Tree :=
  (ask 12 (ask 4 (ask 18 (ask 26 (leaf 7) part4_13) (ask 53 (leaf 7) (leaf 5))) (ask 19 (leaf 7) (leaf 5))) (ask 102 (leaf 7) (ask 9 (leaf 5) (leaf 3))))

def part4_372 : Tree :=
  (ask 12 (ask 18 (leaf 7) (leaf 3)) (leaf 3))

def part4_373 : Tree :=
  (ask 126 (leaf 7) (ask 96 (leaf 7) (ask 9 (leaf 5) (leaf 3))))

def part4_374 : Tree :=
  (ask 26 (ask 61 (leaf 7) (leaf 5)) (leaf 5))

def part4_375 : Tree :=
  (ask 96 (leaf 7) (ask 9 (leaf 5) (leaf 3)))

def part4_376 : Tree :=
  (ask 6 (ask 12 (ask 13 (ask 19 part4_365 part4_366) (ask 33 part4_367 part4_263)) (ask 112 (ask 27 part4_368 part4_369) (ask 27 part4_370 (leaf 5)))) (ask 55 (ask 11 (ask 105 part4_371 part4_372) (ask 161 part4_373 part4_374)) (ask 126 (leaf 7) (ask 13 part4_375 (leaf 7)))))

def part4_377 : Tree :=
  (ask 26 (ask 33 (leaf 7) (ask 68 (leaf 7) (leaf 5))) (ask 61 (leaf 7) (leaf 5)))

def part4_378 : Tree :=
  (ask 203 (ask 133 (ask 12 (ask 19 part4_377 part4_194) (ask 42 (leaf 7) part4_211)) (ask 33 (ask 68 (leaf 7) (leaf 5)) (leaf 5))) (ask 33 (ask 68 (ask 103 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5)))

def part4_379 : Tree :=
  (ask 124 (leaf 7) (ask 13 (leaf 5) (leaf 3)))

def part4_380 : Tree :=
  (ask 9 (leaf 5) (leaf 2))

def part4_381 : Tree :=
  (ask 185 (ask 98 (ask 12 (ask 19 part4_377 part4_379) (ask 42 (leaf 7) part4_211)) (ask 33 (ask 68 (leaf 7) (leaf 5)) (leaf 5))) (ask 63 (leaf 7) (ask 133 (leaf 7) (ask 33 (leaf 7) part4_380))))

def part4_382 : Tree :=
  (ask 63 (leaf 7) (ask 98 (leaf 7) (ask 133 (leaf 7) (ask 33 (leaf 7) (leaf 5)))))

def part4_383 : Tree :=
  (ask 3 (ask 17 (ask 24 (ask 31 (leaf 7) part4_185) (ask 59 (leaf 7) part4_196)) (ask 47 (leaf 7) (ask 52 (leaf 7) (leaf 5)))) (ask 33 (leaf 7) (ask 103 (leaf 7) (leaf 5))))

def part4_384 : Tree :=
  (ask 89 (leaf 7) (ask 124 (leaf 7) (leaf 5)))

def part4_385 : Tree :=
  (ask 194 (leaf 7) (ask 8 (leaf 5) (leaf 3)))

def part4_386 : Tree :=
  (ask 47 (leaf 7) (ask 82 (leaf 7) (leaf 5)))

def part4_387 : Tree :=
  (ask 9 (leaf 5) (leaf 3))

def part4_388 : Tree :=
  (ask 12 (ask 68 (ask 19 (ask 10 part4_383 (leaf 7)) (ask 54 part4_384 part4_240)) (ask 33 (ask 89 part4_226 part4_385) (ask 103 part4_131 (leaf 5)))) (ask 77 (ask 33 (ask 19 part4_386 part4_194) (ask 63 (leaf 7) part4_387)) (ask 47 (ask 82 (leaf 7) (leaf 5)) (leaf 5))))

def part4_389 : Tree :=
  (ask 27 (ask 34 (leaf 7) (ask 69 (leaf 7) (leaf 5))) (ask 62 (leaf 7) (leaf 5)))

def part4_390 : Tree :=
  (ask 48 (leaf 7) (leaf 5))

def part4_391 : Tree :=
  (ask 2 (leaf 5) (leaf 3))

def part4_392 : Tree :=
  (ask 6 (ask 35 (ask 41 (ask 13 part4_389 part4_390) (ask 161 (leaf 7) part4_391)) (ask 20 (ask 41 (leaf 7) (leaf 3)) (leaf 3))) (ask 126 (ask 161 (leaf 7) (ask 27 part4_286 (leaf 7))) (ask 161 (ask 13 (leaf 5) (leaf 7)) (leaf 5))))

def part4_393 : Tree :=
  (ask 161 (ask 12 (ask 19 (ask 26 part4_46 part4_13) (ask 54 (leaf 7) (leaf 5))) (ask 42 (leaf 7) (leaf 5))) (ask 61 (ask 26 (leaf 7) (ask 2 (leaf 5) (leaf 3))) (leaf 5)))

def part4_394 : Tree :=
  (ask 61 (ask 131 (ask 26 (leaf 7) (ask 2 (leaf 5) (leaf 2))) (leaf 5)) (leaf 5))

def part4_395 : Tree :=
  (ask 196 (ask 12 (ask 19 (ask 26 part4_46 part4_13) (ask 54 (leaf 7) (leaf 5))) (ask 42 (leaf 7) (leaf 5))) (ask 26 (ask 61 (leaf 7) (ask 4 (leaf 5) (leaf 3))) (leaf 5)))

def part4_396 : Tree :=
  (ask 61 (ask 166 (ask 26 (leaf 7) (ask 2 (leaf 5) (leaf 3))) (leaf 5)) (leaf 5))

def part4_397 : Tree :=
  (ask 61 (ask 161 (ask 96 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5))

def part4_398 : Tree :=
  (ask 56 (ask 3 (ask 19 (ask 17 part4_340 part4_346) (ask 84 part4_358 part4_361)) (ask 115 (ask 98 part4_376 part4_378) (ask 80 part4_381 part4_382))) (ask 91 (ask 196 (ask 26 part4_388 part4_392) (ask 126 part4_393 part4_394)) (ask 126 (ask 161 part4_395 part4_396) (ask 26 part4_397 (leaf 5)))))

def part4_399 : Tree :=
  (ask 10 (ask 17 (ask 24 (ask 31 (leaf 7) part4_185) (ask 59 (leaf 7) part4_196)) (ask 47 (leaf 7) (ask 52 (leaf 7) (leaf 5)))) (ask 75 (leaf 7) (ask 110 (leaf 7) (leaf 5))))

def part4_400 : Tree :=
  (ask 96 (ask 131 (leaf 7) (leaf 5)) (leaf 5))

def part4_401 : Tree :=
  (ask 10 (leaf 5) (leaf 3))

def part4_402 : Tree :=
  (ask 40 (ask 12 (ask 26 (ask 3 part4_399 (leaf 7)) (ask 61 part4_319 part4_400)) (ask 47 (ask 26 part4_341 part4_13) (ask 82 part4_345 (leaf 5)))) (ask 35 (ask 61 (ask 12 part4_22 part4_148) (ask 196 (leaf 7) part4_401)) (ask 75 (ask 110 (leaf 7) (leaf 5)) (leaf 5))))

def part4_403 : Tree :=
  (ask 56 (leaf 7) (ask 126 (leaf 7) (leaf 5)))

def part4_404 : Tree :=
  (ask 16 (leaf 5) (leaf 3))

def part4_405 : Tree :=
  (ask 154 (ask 49 (ask 35 (ask 42 part4_403 part4_1) (ask 70 (leaf 7) (leaf 5))) (ask 175 (ask 84 (leaf 7) (leaf 5)) (ask 3 (leaf 3) (leaf 2)))) (ask 84 (ask 70 (ask 49 (leaf 7) part4_404) (leaf 3)) (ask 13 (leaf 5) (ask 10 (leaf 5) (leaf 3)))))

def part4_406 : Tree :=
  (ask 134 (ask 12 (ask 40 (ask 26 part4_46 part4_13) (ask 145 (leaf 7) part4_59)) (ask 42 (leaf 7) (ask 3 (leaf 5) (leaf 3)))) (leaf 7))

def part4_407 : Tree :=
  (ask 49 (leaf 7) (ask 84 (leaf 7) (ask 119 (leaf 7) (ask 19 (leaf 7) (leaf 5)))))

def part4_408 : Tree :=
  (ask 26 (ask 40 (leaf 7) (ask 75 (leaf 7) (leaf 5))) (ask 61 (leaf 7) (leaf 5)))

def part4_409 : Tree :=
  (ask 3 (leaf 3) (leaf 2))

def part4_410 : Tree :=
  (ask 15 (leaf 5) (leaf 2))

def part4_411 : Tree :=
  (ask 11 (leaf 3) (leaf 2))

def part4_412 : Tree :=
  (ask 161 (ask 133 (ask 19 (ask 12 part4_408 part4_148) (ask 49 (leaf 7) part4_401)) (ask 40 (ask 19 (leaf 7) part4_409) (leaf 3))) (ask 166 (ask 19 (ask 61 (leaf 7) part4_410) (leaf 2)) (ask 13 (leaf 5) (ask 19 (leaf 5) part4_411))))

def part4_413 : Tree :=
  (ask 96 (ask 26 (ask 19 (ask 56 (leaf 7) (leaf 5)) (ask 3 (leaf 3) (leaf 2))) (leaf 5)) (leaf 5))

def part4_414 : Tree :=
  (ask 49 (ask 70 (ask 196 (leaf 7) (ask 61 (leaf 7) part4_59)) (ask 19 (ask 40 (leaf 7) (leaf 3)) (leaf 3))) (ask 19 (ask 40 (ask 61 (leaf 7) (leaf 3)) (leaf 3)) (leaf 3)))

def part4_415 : Tree :=
  (ask 29 (ask 10 (leaf 5) (leaf 3)) (leaf 7))

def part4_416 : Tree :=
  (ask 56 (leaf 7) (leaf 5))

def part4_417 : Tree :=
  (ask 61 (ask 196 (leaf 7) (ask 166 (leaf 7) (ask 15 part4_360 (leaf 7)))) (ask 161 (ask 36 (ask 49 part4_357 (leaf 3)) (ask 196 (leaf 7) part4_415)) (ask 126 (ask 49 part4_416 part4_409) (leaf 5))))

def part4_418 : Tree :=
  (ask 91 (ask 98 (ask 61 (ask 12 part4_46 part4_148) (ask 196 (leaf 7) part4_59)) (ask 33 (ask 68 (leaf 7) (leaf 5)) (leaf 5))) (ask 26 (ask 82 (ask 61 part4_6 part4_360) (leaf 3)) (ask 4 (leaf 5) (ask 19 (leaf 5) (leaf 3)))))

def part4_419 : Tree :=
  (ask 44 (leaf 5) (leaf 3))

def part4_420 : Tree :=
  (ask 57 (ask 162 (ask 19 (ask 26 part4_6 part4_419) (ask 10 (leaf 5) (leaf 3))) (leaf 7)) (leaf 7))

def part4_421 : Tree :=
  (ask 92 (ask 204 (ask 61 (ask 33 (leaf 7) (leaf 5)) (ask 19 (leaf 5) part4_409)) (leaf 7)) (leaf 7))

def part4_422 : Tree :=
  (ask 92 (ask 99 (ask 40 (ask 26 part4_6 (leaf 5)) (ask 4 (leaf 5) (leaf 3))) (leaf 7)) (leaf 7))

def part4_423 : Tree :=
  (ask 8 (ask 91 (ask 78 (ask 19 part4_402 part4_405) (ask 29 part4_406 part4_407)) (ask 148 (ask 126 part4_412 part4_413) (ask 141 part4_414 part4_417))) (ask 120 (ask 15 (ask 29 part4_418 part4_420) (ask 50 part4_421 (leaf 7))) (ask 29 (ask 57 part4_422 (leaf 7)) (leaf 7))))

def part4_424 : Tree :=
  (ask 16 (ask 23 (ask 30 (leaf 7) (ask 65 (leaf 7) part4_130)) (ask 63 (leaf 7) (ask 58 (leaf 7) part4_52))) (ask 46 (leaf 7) (ask 81 (leaf 7) (ask 51 (leaf 7) (leaf 5)))))

def part4_425 : Tree :=
  (ask 49 (leaf 7) (ask 84 (leaf 7) (ask 119 (leaf 7) (leaf 5))))

def part4_426 : Tree :=
  (ask 147 (leaf 7) (leaf 5))

def part4_427 : Tree :=
  (ask 140 (leaf 7) (leaf 5))

def part4_428 : Tree :=
  (ask 200 (leaf 7) (leaf 5))

def part4_429 : Tree :=
  (ask 60 (ask 42 (ask 2 (ask 9 part4_424 part4_425) (leaf 7)) (ask 77 (leaf 7) (ask 112 (leaf 7) part4_426))) (ask 95 (ask 70 (leaf 7) (ask 105 (leaf 7) part4_427)) (ask 130 (ask 165 (leaf 7) part4_428) (ask 165 part4_428 (leaf 5)))))

def part4_430 : Tree :=
  (ask 116 (leaf 7) (leaf 5))

def part4_431 : Tree :=
  (ask 91 (ask 70 (ask 46 (leaf 7) (ask 81 (leaf 7) part4_430)) (ask 105 (leaf 7) (ask 140 (leaf 7) (leaf 5)))) (ask 126 (ask 161 (leaf 7) (ask 196 (leaf 7) (leaf 5))) (ask 161 (ask 196 (leaf 7) (leaf 5)) (leaf 5))))

def part4_432 : Tree :=
  (ask 130 (leaf 7) (leaf 5))

def part4_433 : Tree :=
  (ask 46 (ask 49 (ask 60 (leaf 7) (ask 95 (leaf 7) part4_432)) (ask 84 (leaf 7) (ask 119 (leaf 7) (leaf 5)))) (ask 81 (leaf 7) (ask 116 (leaf 7) (leaf 5))))

def part4_434 : Tree :=
  (ask 109 (ask 144 (leaf 7) (ask 179 (leaf 7) (leaf 5))) (ask 144 (ask 179 (leaf 7) (leaf 5)) (leaf 5)))

def part4_435 : Tree :=
  (ask 10 (ask 17 (ask 24 (ask 31 (leaf 7) part4_185) (ask 59 (leaf 7) part4_196)) (ask 67 (leaf 7) (ask 52 (leaf 7) (leaf 5)))) (ask 60 (leaf 7) (ask 95 (leaf 7) (leaf 5))))

def part4_436 : Tree :=
  (ask 77 (leaf 7) (ask 182 (leaf 7) (ask 20 (leaf 5) (leaf 3))))

def part4_437 : Tree :=
  (ask 102 (ask 172 (leaf 7) (leaf 5)) (leaf 5))

def part4_438 : Tree :=
  (ask 9 (ask 16 (ask 23 (ask 30 (leaf 7) part4_49) (ask 58 (leaf 7) part4_52)) (ask 46 (leaf 7) (ask 51 (leaf 7) (leaf 5)))) (ask 39 (leaf 7) (ask 74 (leaf 7) (leaf 5))))

def part4_439 : Tree :=
  (ask 102 (leaf 7) (leaf 5))

def part4_440 : Tree :=
  (ask 168 (leaf 7) (ask 6 (leaf 5) (leaf 3)))

def part4_441 : Tree :=
  (ask 193 (leaf 7) (leaf 5))

def part4_442 : Tree :=
  (ask 18 (ask 32 (ask 39 (ask 56 part4_429 part4_431) (ask 74 part4_433 part4_434)) (ask 137 (ask 3 part4_435 (leaf 7)) (ask 67 part4_436 part4_437))) (ask 123 (ask 32 (ask 2 part4_438 (leaf 7)) (ask 67 (leaf 7) part4_439)) (ask 158 (ask 63 (leaf 7) part4_440) (ask 88 part4_441 (leaf 5)))))

def part4_443 : Tree :=
  (ask 10 (ask 17 (ask 24 (ask 31 (leaf 7) part4_185) (ask 59 (leaf 7) part4_196)) (ask 32 (leaf 7) (ask 52 (leaf 7) (leaf 5)))) (ask 60 (leaf 7) (ask 95 (leaf 7) (leaf 5))))

def part4_444 : Tree :=
  (ask 123 (leaf 7) (leaf 5))

def part4_445 : Tree :=
  (ask 154 (leaf 7) (ask 1 (leaf 5) (leaf 3)))

def part4_446 : Tree :=
  (ask 74 (leaf 7) (leaf 5))

def part4_447 : Tree :=
  (ask 144 (leaf 7) (leaf 5))

def part4_448 : Tree :=
  (ask 84 (ask 109 (ask 18 (ask 3 part4_443 (leaf 7)) (ask 88 (leaf 7) part4_444)) (ask 119 (ask 49 (leaf 7) part4_445) (ask 39 part4_446 (leaf 5)))) (ask 39 (ask 74 (ask 109 (leaf 7) part4_447) (ask 109 part4_447 (leaf 5))) (ask 74 (ask 109 part4_447 (leaf 5)) (leaf 5))))

def part4_449 : Tree :=
  (ask 2 (ask 16 (ask 23 (ask 30 (leaf 7) part4_49) (ask 58 (leaf 7) part4_52)) (ask 46 (leaf 7) (ask 51 (leaf 7) (leaf 5)))) (ask 32 (leaf 7) (ask 67 (leaf 7) (leaf 5))))

def part4_450 : Tree :=
  (ask 109 (leaf 7) (leaf 5))

def part4_451 : Tree :=
  (ask 203 (leaf 7) (ask 2 (leaf 5) (leaf 3)))

def part4_452 : Tree :=
  (ask 88 (leaf 7) (leaf 5))

def part4_453 : Tree :=
  (ask 56 (ask 84 (leaf 7) (leaf 5)) (leaf 3))

def part4_454 : Tree :=
  (ask 119 (leaf 7) (leaf 5))

def part4_455 : Tree :=
  (ask 74 (ask 158 (ask 4 (ask 9 part4_449 (leaf 7)) (ask 39 (leaf 7) part4_450)) (ask 133 (ask 98 (leaf 7) part4_451) (ask 18 part4_452 (leaf 5)))) (ask 98 (ask 49 (ask 119 (leaf 7) part4_453) (ask 84 part4_454 (leaf 5))) (ask 56 (ask 119 part4_207 part4_391) (leaf 3))))

def part4_456 : Tree :=
  (ask 168 (ask 133 (ask 74 (ask 18 (leaf 7) part4_452) (ask 119 (leaf 7) part4_286)) (ask 18 (ask 88 (leaf 7) (leaf 5)) (leaf 5))) (ask 18 (ask 88 (ask 123 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5)))

def part4_457 : Tree :=
  (ask 1 (ask 15 (leaf 7) (leaf 5)) (leaf 7))

def part4_458 : Tree :=
  (ask 84 (ask 98 (ask 105 (leaf 7) (ask 175 (leaf 7) part4_457)) (ask 133 (leaf 7) (ask 168 (leaf 7) (leaf 5)))) (ask 119 (leaf 7) (ask 154 (leaf 7) (leaf 5))))

def part4_459 : Tree :=
  (ask 91 (leaf 7) (ask 126 (leaf 7) (leaf 5)))

def part4_460 : Tree :=
  (ask 112 (leaf 7) (leaf 5))

def part4_461 : Tree :=
  (ask 168 (leaf 7) (leaf 5))

def part4_462 : Tree :=
  (ask 63 (leaf 7) (leaf 5))

def part4_463 : Tree :=
  (ask 10 (leaf 7) (leaf 5))

def part4_464 : Tree :=
  (ask 70 (ask 63 (ask 42 (ask 56 part4_458 part4_459) (ask 77 (leaf 7) part4_460)) (ask 98 (ask 133 (leaf 7) part4_461) (ask 133 part4_461 (leaf 5)))) (ask 105 (ask 133 (ask 175 (leaf 7) part4_457) (ask 175 part4_462 (leaf 3))) (ask 175 (ask 3 part4_463 (leaf 7)) (leaf 5))))

def part4_465 : Tree :=
  (ask 154 (ask 133 (ask 70 (ask 84 (leaf 7) part4_454) (ask 105 (leaf 7) (leaf 5))) (ask 175 (ask 63 (leaf 7) (leaf 5)) (ask 3 (leaf 3) (leaf 2)))) (ask 84 (ask 70 (ask 133 part4_454 (leaf 3)) (leaf 3)) (ask 1 (leaf 5) (ask 10 (leaf 5) (leaf 3)))))

def part4_466 : Tree :=
  (ask 70 (ask 98 (ask 49 (ask 175 (leaf 7) part4_457) (ask 84 (leaf 7) (leaf 5))) (ask 203 (leaf 7) (ask 20 (leaf 5) (leaf 3)))) (ask 175 (ask 3 (ask 10 (leaf 7) (leaf 5)) (leaf 7)) (ask 1 (leaf 5) (ask 4 (leaf 5) (leaf 3)))))

def part4_467 : Tree :=
  (ask 70 (ask 175 (ask 3 (ask 10 (leaf 7) (leaf 5)) (leaf 7)) (leaf 5)) (leaf 5))

def part4_468 : Tree :=
  (ask 3 (ask 10 (ask 24 (ask 31 (leaf 7) part4_185) (ask 59 (leaf 7) part4_196)) (ask 65 (leaf 7) (ask 45 (leaf 7) (leaf 5)))) (ask 58 (leaf 7) (ask 93 (leaf 7) (leaf 5))))

def part4_469 : Tree :=
  (ask 9 (leaf 7) (ask 79 (leaf 7) (leaf 5)))

def part4_470 : Tree :=
  (ask 140 (leaf 7) (ask 29 (leaf 5) (leaf 3)))

def part4_471 : Tree :=
  (ask 105 (leaf 7) (leaf 5))

def part4_472 : Tree :=
  (ask 1 (leaf 5) (leaf 3))

def part4_473 : Tree :=
  (ask 16 (ask 44 (ask 30 (ask 17 part4_468 (leaf 7)) (ask 65 part4_130 part4_24)) (ask 49 (ask 65 part4_469 part4_470) (ask 9 part4_55 (leaf 5)))) (ask 56 (ask 49 (ask 70 part4_459 part4_471) (ask 154 (leaf 7) part4_472)) (ask 91 (ask 126 (leaf 7) (leaf 5)) (leaf 5))))

def part4_474 : Tree :=
  (ask 6 (ask 34 (ask 48 (leaf 7) (ask 83 (leaf 7) (leaf 5))) (ask 69 (leaf 7) (leaf 5))) (ask 41 (leaf 7) (leaf 5)))

def part4_475 : Tree :=
  (ask 140 (leaf 7) (ask 8 (leaf 5) (leaf 3)))

def part4_476 : Tree :=
  (ask 41 (leaf 7) (leaf 3))

def part4_477 : Tree :=
  (ask 203 (leaf 7) (ask 20 (leaf 5) (leaf 3)))

def part4_478 : Tree :=
  (ask 98 (leaf 7) (leaf 5))

def part4_479 : Tree :=
  (ask 1 (leaf 3) (leaf 2))

def part4_480 : Tree :=
  (ask 37 (ask 13 (ask 77 (ask 20 part4_474 part4_475) (ask 20 part4_476 (leaf 3))) (ask 133 (ask 98 (leaf 7) part4_477) (ask 63 part4_478 (leaf 5)))) (ask 203 (leaf 7) (ask 16 (ask 119 part4_462 part4_479) (leaf 7))))

def part4_481 : Tree :=
  (ask 70 (leaf 7) (ask 105 (leaf 7) (leaf 5)))

def part4_482 : Tree :=
  (ask 39 (ask 56 (ask 42 (ask 63 part4_481 part4_478) (ask 77 (leaf 7) (leaf 5))) (ask 77 (ask 91 (leaf 7) (leaf 5)) (leaf 3))) (leaf 7))

def part4_483 : Tree :=
  (ask 49 (leaf 7) (ask 84 (leaf 7) (ask 119 (leaf 7) (ask 154 (leaf 7) (leaf 5)))))

def part4_484 : Tree :=
  (ask 63 (ask 70 (leaf 7) (ask 105 (leaf 7) (leaf 5))) (ask 98 (leaf 7) (leaf 5)))

def part4_485 : Tree :=
  (ask 126 (leaf 7) (leaf 5))

def part4_486 : Tree :=
  (ask 91 (ask 182 (ask 119 (ask 56 part4_484 part4_485) (ask 203 part4_210 part4_409)) (ask 56 (ask 77 (leaf 7) (leaf 3)) (leaf 3))) (ask 56 (ask 49 (ask 63 part4_485 (leaf 2)) (leaf 2)) (ask 17 (leaf 5) (ask 23 (leaf 5) part4_479))))

def part4_487 : Tree :=
  (ask 126 (ask 91 (ask 56 (leaf 7) (ask 8 (leaf 5) (leaf 3))) (ask 17 (leaf 5) (ask 3 (leaf 5) (leaf 2)))) (leaf 5))

def part4_488 : Tree :=
  (ask 20 (leaf 5) (leaf 3))

def part4_489 : Tree :=
  (ask 77 (ask 98 (ask 56 (leaf 7) (ask 4 part4_488 (leaf 7))) (ask 56 (ask 119 (leaf 7) (leaf 3)) (leaf 3))) (ask 56 (ask 98 (ask 119 (leaf 7) (leaf 3)) (leaf 3)) (leaf 3)))

def part4_490 : Tree :=
  (ask 4 (ask 20 (leaf 5) (leaf 3)) (leaf 7))

def part4_491 : Tree :=
  (ask 98 (leaf 7) (leaf 3))

def part4_492 : Tree :=
  (ask 18 (ask 91 (ask 77 (ask 56 (leaf 7) part4_490) (ask 56 part4_491 (leaf 3))) (ask 53 (leaf 5) (ask 77 part4_416 part4_409))) (ask 56 (leaf 7) (ask 4 (ask 25 part4_391 (leaf 7)) (leaf 7))))

def part4_493 : Tree :=
  (ask 11 (ask 25 (ask 53 (ask 4 part4_442 part4_448) (ask 63 part4_455 part4_456)) (ask 140 (ask 49 part4_464 part4_465) (ask 105 part4_466 part4_467))) (ask 161 (ask 102 (ask 23 part4_473 part4_480) (ask 4 part4_482 part4_483)) (ask 32 (ask 196 part4_486 part4_487) (ask 151 part4_489 part4_492))))

def part4_494 : Tree :=
  (ask 67 (leaf 7) (ask 102 (leaf 7) (leaf 5)))

def part4_495 : Tree :=
  (ask 95 (leaf 7) (leaf 5))

def part4_496 : Tree :=
  (ask 11 (ask 18 (ask 25 (ask 32 (leaf 7) part4_494) (ask 60 (leaf 7) part4_495)) (ask 58 (leaf 7) (ask 53 (leaf 7) (leaf 5)))) (ask 16 (leaf 7) (ask 86 (leaf 7) (leaf 5))))

def part4_497 : Tree :=
  (ask 156 (leaf 7) (ask 126 (leaf 7) (ask 3 (leaf 5) (leaf 3))))

def part4_498 : Tree :=
  (ask 16 (ask 121 (leaf 7) (leaf 5)) (leaf 5))

def part4_499 : Tree :=
  (ask 56 (leaf 7) (ask 8 (leaf 5) (leaf 3)))

def part4_500 : Tree :=
  (ask 105 (leaf 7) (ask 6 (leaf 5) (leaf 3)))

def part4_501 : Tree :=
  (ask 45 (leaf 7) (leaf 5))

def part4_502 : Tree :=
  (ask 63 (ask 70 (leaf 7) (leaf 5)) (ask 6 (leaf 5) (leaf 3)))

def part4_503 : Tree :=
  (ask 63 (leaf 7) (leaf 3))

def part4_504 : Tree :=
  (ask 30 (ask 23 (ask 51 (ask 4 part4_496 (leaf 7)) (ask 86 part4_497 part4_498)) (ask 63 (ask 86 part4_39 part4_499) (ask 58 part4_52 (leaf 5)))) (ask 3 (ask 140 (ask 45 part4_8 part4_500) (ask 10 part4_501 (leaf 5))) (ask 126 (ask 17 part4_502 (leaf 7)) (ask 42 part4_503 (leaf 3)))))

def part4_505 : Tree :=
  (ask 6 (ask 13 (ask 62 (leaf 7) (ask 97 (leaf 7) (leaf 5))) (ask 48 (leaf 7) (leaf 5))) (ask 41 (leaf 7) (leaf 5)))

def part4_506 : Tree :=
  (ask 182 (leaf 7) (ask 8 (leaf 5) (leaf 3)))

def part4_507 : Tree :=
  (ask 56 (leaf 7) (leaf 3))

def part4_508 : Tree :=
  (ask 15 (leaf 5) (leaf 3))

def part4_509 : Tree :=
  (ask 9 (ask 27 (ask 119 (ask 20 part4_505 part4_475) (ask 20 part4_476 (leaf 3))) (ask 42 (ask 77 (leaf 7) part4_506) (ask 77 part4_426 (leaf 5)))) (ask 16 (ask 58 (ask 42 part4_507 part4_508) (leaf 7)) (leaf 7)))

def part4_510 : Tree :=
  (ask 77 (leaf 7) (ask 182 (leaf 7) (leaf 5)))

def part4_511 : Tree :=
  (ask 147 (ask 56 (ask 63 (ask 70 part4_510 part4_471) (ask 98 (leaf 7) (leaf 5))) (ask 161 (leaf 7) (ask 2 (leaf 5) (leaf 3)))) (ask 77 (ask 182 (leaf 7) (leaf 5)) (leaf 5)))

def part4_512 : Tree :=
  (ask 77 (ask 182 (ask 147 (leaf 7) (ask 3 (leaf 5) (leaf 3))) (leaf 5)) (leaf 5))

def part4_513 : Tree :=
  (ask 112 (ask 42 (ask 98 (ask 49 part4_481 part4_217) (ask 203 (leaf 7) part4_488)) (ask 147 (leaf 7) (ask 3 (leaf 5) (leaf 3)))) (ask 42 (ask 77 (leaf 7) (leaf 5)) (leaf 5)))

def part4_514 : Tree :=
  (ask 42 (leaf 7) (ask 112 (leaf 7) (ask 182 (leaf 7) (ask 4 (leaf 5) (leaf 2)))))

def part4_515 : Tree :=
  (ask 40 (ask 54 (ask 42 (ask 56 (leaf 7) (leaf 5)) (leaf 5)) (leaf 7)) (leaf 7))

def part4_516 : Tree :=
  (ask 77 (ask 84 (leaf 7) (ask 119 (leaf 7) (leaf 5))) (ask 112 (leaf 7) (leaf 5)))

def part4_517 : Tree :=
  (ask 42 (ask 49 (ask 63 (ask 70 part4_516 part4_471) (ask 98 (leaf 7) (leaf 5))) (ask 84 (ask 119 (leaf 7) (leaf 5)) (leaf 5))) (ask 112 (ask 84 (ask 77 (leaf 7) (leaf 5)) (ask 3 (leaf 5) (leaf 3))) (leaf 5)))

def part4_518 : Tree :=
  (ask 33 (ask 75 (ask 49 (ask 42 (leaf 7) (leaf 5)) (ask 1 (leaf 5) (leaf 3))) (leaf 7)) (leaf 7))

def part4_519 : Tree :=
  (ask 68 (ask 96 (ask 49 (ask 42 (leaf 7) (leaf 5)) (ask 1 (leaf 5) (leaf 2))) (leaf 7)) (leaf 7))

def part4_520 : Tree :=
  (ask 75 (ask 103 (ask 56 (ask 42 part4_210 (leaf 5)) (ask 8 (leaf 5) (leaf 3))) (leaf 7)) (leaf 7))

def part4_521 : Tree :=
  (ask 19 (ask 124 (ask 112 (ask 2 part4_504 part4_509) (ask 42 part4_511 part4_512)) (ask 61 (ask 166 part4_513 part4_514) (ask 33 part4_515 (leaf 7)))) (ask 26 (ask 131 (ask 61 part4_517 part4_518) (ask 40 part4_519 (leaf 7))) (ask 33 (ask 40 part4_520 (leaf 7)) (leaf 7))))

def part4_522 : Tree :=
  (ask 104 (leaf 7) (ask 139 (leaf 7) (leaf 5)))

def part4_523 : Tree :=
  (ask 8 (ask 15 (ask 22 (ask 69 (leaf 7) part4_522) (ask 57 (leaf 7) part4_29)) (ask 55 (leaf 7) (ask 50 (leaf 7) (leaf 5)))) (ask 48 (leaf 7) (ask 83 (leaf 7) (leaf 5))))

def part4_524 : Tree :=
  (ask 84 (leaf 7) (ask 69 (leaf 7) (leaf 5)))

def part4_525 : Tree :=
  (ask 69 (ask 104 (leaf 7) (leaf 5)) (leaf 5))

def part4_526 : Tree :=
  (ask 175 (leaf 7) (ask 2 (ask 30 (leaf 7) (leaf 5)) (leaf 7)))

def part4_527 : Tree :=
  (ask 98 (ask 49 (leaf 7) (leaf 5)) (leaf 3))

def part4_528 : Tree :=
  (ask 4 (ask 25 (leaf 7) (leaf 5)) (leaf 7))

def part4_529 : Tree :=
  (ask 63 (ask 70 (leaf 7) (ask 175 (leaf 7) (leaf 5))) (ask 133 (leaf 7) (leaf 5)))

def part4_530 : Tree :=
  (ask 133 (ask 84 (leaf 7) (leaf 5)) (ask 3 (leaf 3) (leaf 2)))

def part4_531 : Tree :=
  (ask 13 (ask 20 (ask 34 (ask 1 part4_523 (leaf 7)) (ask 49 part4_524 part4_525)) (ask 70 (ask 119 part4_526 part4_527) (ask 175 part4_528 (leaf 5)))) (ask 62 (ask 98 (ask 49 part4_529 part4_530) (ask 63 part4_207 (leaf 5))) (ask 63 (leaf 7) (ask 98 (leaf 7) part4_207))))

def part4_532 : Tree :=
  (ask 49 (ask 70 (leaf 7) (ask 175 (leaf 7) (leaf 5))) (ask 84 (leaf 7) (leaf 5)))

def part4_533 : Tree :=
  (ask 42 (leaf 7) (leaf 5))

def part4_534 : Tree :=
  (ask 147 (ask 161 (ask 98 (ask 42 part4_532 part4_460) (ask 203 (leaf 7) part4_391)) (ask 98 (ask 119 (leaf 7) part4_479) (leaf 3))) (ask 182 (ask 49 (ask 63 part4_533 (leaf 2)) (leaf 2)) (ask 11 (leaf 5) (ask 23 (leaf 5) part4_479))))

def part4_535 : Tree :=
  (ask 175 (leaf 7) (leaf 5))

def part4_536 : Tree :=
  (ask 82 (ask 119 (ask 63 (ask 70 part4_459 part4_535) (ask 98 (leaf 7) (leaf 5))) (ask 161 (ask 49 (leaf 7) (leaf 5)) (ask 1 (leaf 3) (leaf 2)))) (leaf 7))

def part4_537 : Tree :=
  (ask 42 (leaf 7) (ask 77 (leaf 7) (ask 112 (leaf 7) (ask 147 (leaf 7) (leaf 5)))))

def part4_538 : Tree :=
  (ask 23 (leaf 5) (ask 1 (leaf 3) (leaf 2)))

def part4_539 : Tree :=
  (ask 17 (ask 175 (ask 38 (ask 10 part4_359 part4_501) (ask 98 (leaf 7) part4_488)) (ask 10 (ask 45 (leaf 7) (leaf 5)) (leaf 5))) (ask 98 (ask 24 (ask 77 part4_535 part4_538) (leaf 7)) (ask 77 (ask 119 (leaf 7) (leaf 3)) (leaf 3))))

def part4_540 : Tree :=
  (ask 175 (ask 2 (ask 30 (ask 65 (leaf 7) (leaf 5)) (leaf 5)) (ask 58 (ask 29 (leaf 5) (leaf 3)) (leaf 7))) (leaf 5))

def part4_541 : Tree :=
  (ask 70 (leaf 7) (leaf 5))

def part4_542 : Tree :=
  (ask 77 (ask 98 (ask 19 (ask 161 part4_541 (leaf 3)) (leaf 7)) (ask 119 (ask 161 (leaf 7) (leaf 3)) (leaf 3))) (ask 98 (ask 119 (ask 161 (leaf 7) (leaf 3)) (leaf 3)) (leaf 3)))

def part4_543 : Tree :=
  (ask 61 (ask 2 (leaf 5) (leaf 3)) (leaf 7))

def part4_544 : Tree :=
  (ask 119 (leaf 7) (leaf 3))

def part4_545 : Tree :=
  (ask 12 (ask 70 (ask 98 (ask 19 part4_543 (leaf 7)) (ask 77 part4_544 (leaf 3))) (ask 47 (leaf 5) (ask 33 part4_391 (leaf 7)))) (ask 19 (ask 33 (ask 61 part4_286 (leaf 7)) (leaf 7)) (leaf 7)))

def part4_546 : Tree :=
  (ask 126 (leaf 7) (ask 161 (leaf 7) (leaf 5)))

def part4_547 : Tree :=
  (ask 140 (ask 91 (ask 77 (ask 70 part4_546 part4_535) (ask 182 (leaf 7) part4_314)) (ask 126 (ask 161 (leaf 7) (leaf 5)) (leaf 5))) (ask 70 (ask 77 (ask 161 part4_535 part4_391) (leaf 3)) (ask 29 (leaf 5) (ask 2 (leaf 5) (leaf 3)))))

def part4_548 : Tree :=
  (ask 91 (leaf 7) (leaf 5))

def part4_549 : Tree :=
  (ask 82 (ask 187 (ask 119 (ask 70 part4_548 (leaf 5)) (ask 2 (leaf 5) (leaf 3))) (leaf 7)) (leaf 7))

def part4_550 : Tree :=
  (ask 119 (ask 103 (ask 140 (ask 91 (leaf 7) (leaf 5)) (ask 2 (leaf 5) (leaf 3))) (leaf 7)) (ask 19 (leaf 3) (ask 77 (leaf 7) (ask 1 (leaf 3) (leaf 2)))))

def part4_551 : Tree :=
  (ask 77 (ask 119 (ask 140 (leaf 7) (leaf 3)) (leaf 3)) (leaf 3))

def part4_552 : Tree :=
  (ask 182 (ask 19 (ask 140 (ask 63 part4_548 (leaf 5)) (ask 2 (leaf 5) (leaf 3))) (leaf 7)) (ask 140 (ask 161 (leaf 7) (leaf 3)) (leaf 3)))

def part4_553 : Tree :=
  (ask 140 (ask 161 (ask 182 (leaf 7) (leaf 3)) (leaf 3)) (leaf 3))

def part4_554 : Tree :=
  (ask 56 (ask 140 (ask 96 (ask 77 part4_531 part4_534) (ask 12 part4_536 part4_537)) (ask 26 (ask 70 part4_539 part4_540) (ask 40 part4_542 part4_545))) (ask 98 (ask 203 (ask 19 part4_547 part4_549) (ask 182 part4_550 part4_551)) (ask 77 (ask 119 part4_552 part4_553) (ask 119 part4_553 (leaf 3)))))

def part4_555 : Tree :=
  (ask 15 (leaf 7) (ask 2 (ask 30 (leaf 7) (leaf 5)) (leaf 7)))

def part4_556 : Tree :=
  (ask 140 (ask 63 (ask 56 (ask 1 part4_555 (leaf 7)) (ask 91 (leaf 7) (leaf 5))) (ask 168 (leaf 7) (ask 6 (leaf 5) (leaf 3)))) (ask 8 (ask 15 (ask 50 (leaf 7) (leaf 5)) (leaf 5)) (ask 36 (ask 2 (leaf 5) (leaf 3)) (leaf 7))))

def part4_557 : Tree :=
  (ask 140 (ask 1 (ask 15 (ask 50 (leaf 7) (leaf 5)) (leaf 5)) (ask 8 (ask 3 (leaf 5) (leaf 2)) (leaf 7))) (leaf 5))

def part4_558 : Tree :=
  (ask 11 (leaf 5) (ask 3 (leaf 3) (leaf 2)))

def part4_559 : Tree :=
  (ask 1 (leaf 5) (leaf 2))

def part4_560 : Tree :=
  (ask 175 (ask 98 (ask 12 (ask 119 part4_427 part4_558) (leaf 7)) (ask 56 (ask 119 (leaf 7) (leaf 3)) (leaf 3))) (ask 61 (ask 17 (leaf 5) (ask 23 (leaf 5) part4_409)) (ask 63 (ask 26 part4_559 (leaf 7)) (leaf 2))))

def part4_561 : Tree :=
  (ask 208 (ask 82 (ask 103 (ask 2 (leaf 5) (leaf 3)) (ask 49 (leaf 7) (leaf 2))) (leaf 7)) (leaf 7))

def part4_562 : Tree :=
  (ask 61 (ask 98 (ask 147 (ask 182 part4_535 (leaf 3)) (ask 1 (leaf 5) (leaf 2))) (leaf 3)) (ask 63 (ask 119 (leaf 7) (ask 161 (leaf 7) part4_409)) (ask 91 (ask 119 (leaf 7) (leaf 2)) (leaf 2))))

def part4_563 : Tree :=
  (ask 63 (ask 91 (ask 119 (leaf 7) (ask 3 (leaf 3) (leaf 2))) (leaf 2)) (leaf 2))

def part4_564 : Tree :=
  (ask 25 (leaf 3) (ask 55 (leaf 3) (ask 11 (leaf 5) (ask 3 (leaf 3) (leaf 2)))))

def part4_565 : Tree :=
  (ask 175 (ask 56 (ask 33 (ask 29 (leaf 5) (leaf 3)) (ask 49 (leaf 7) (leaf 2))) (leaf 3)) (ask 20 (ask 1 (ask 3 (leaf 5) (leaf 2)) (leaf 2)) (ask 10 (ask 11 (leaf 5) part4_409) (leaf 5))))

def part4_566 : Tree :=
  (ask 1 (ask 15 (ask 50 (leaf 7) (leaf 5)) (leaf 5)) (ask 8 (leaf 5) (leaf 7)))

def part4_567 : Tree :=
  (ask 54 (ask 33 (ask 11 (leaf 5) (leaf 3)) (ask 49 (leaf 7) (leaf 2))) (leaf 7))

def part4_568 : Tree :=
  (ask 15 (ask 11 (leaf 5) (ask 2 (leaf 5) (leaf 3))) (leaf 5))

def part4_569 : Tree :=
  (ask 10 (ask 17 (ask 80 (leaf 7) (ask 8 (leaf 5) (leaf 3))) (leaf 3)) (ask 47 (leaf 5) (ask 19 (ask 8 (leaf 5) (leaf 3)) (leaf 7))))

def part4_570 : Tree :=
  (ask 20 (ask 17 (leaf 5) (ask 1 (leaf 5) (leaf 2))) (leaf 5))

def part4_571 : Tree :=
  (ask 10 (ask 9 (leaf 5) (ask 1 (leaf 5) (leaf 2))) (leaf 5))

def part4_572 : Tree :=
  (ask 140 (ask 63 (ask 26 (ask 1 (leaf 5) (leaf 2)) (leaf 7)) (leaf 2)) (ask 30 (ask 11 (leaf 5) (ask 3 (leaf 3) (leaf 2))) (leaf 5)))

def part4_573 : Tree :=
  (ask 70 (ask 77 (ask 89 (ask 175 part4_556 part4_557) (ask 96 part4_560 part4_561)) (ask 140 (ask 49 part4_562 part4_563) (ask 145 part4_564 part4_565))) (ask 175 (ask 140 (ask 47 part4_566 part4_567) (ask 26 part4_568 part4_569)) (ask 47 (ask 10 part4_570 (leaf 5)) (ask 89 part4_571 part4_572))))

def part4_574 : Tree :=
  (ask 84 (leaf 7) (ask 119 (leaf 7) (leaf 5)))

def part4_575 : Tree :=
  (ask 121 (leaf 7) (ask 1 (leaf 7) (leaf 5)))

def part4_576 : Tree :=
  (ask 5 (ask 6 (ask 37 (ask 49 (leaf 7) part4_574) (ask 72 (leaf 7) part4_30)) (ask 51 (leaf 7) (ask 86 (leaf 7) part4_575))) (ask 35 (leaf 7) (ask 70 (leaf 7) (ask 105 (leaf 7) part4_463))))

def part4_577 : Tree :=
  (ask 158 (leaf 7) (leaf 5))

def part4_578 : Tree :=
  (ask 172 (leaf 7) (leaf 5))

def part4_579 : Tree :=
  (ask 32 (ask 18 (ask 3 (ask 8 part4_576 (leaf 7)) (leaf 7)) (ask 88 (leaf 7) (ask 123 (leaf 7) part4_577))) (ask 67 (ask 102 (leaf 7) (ask 137 (leaf 7) part4_578)) (ask 102 (ask 137 (leaf 7) part4_578) (ask 137 part4_578 (leaf 5)))))

def part4_580 : Tree :=
  (ask 65 (ask 32 (ask 100 (leaf 7) (ask 135 (leaf 7) part4_135)) (ask 67 (leaf 7) (ask 102 (leaf 7) (leaf 5)))) (ask 100 (ask 135 (leaf 7) (ask 170 (leaf 7) (leaf 5))) (ask 135 (ask 170 (leaf 7) (leaf 5)) (leaf 5))))

def part4_581 : Tree :=
  (ask 30 (ask 18 (ask 37 (leaf 7) (ask 72 (leaf 7) part4_30)) (ask 88 (leaf 7) (ask 123 (leaf 7) (leaf 5)))) (ask 65 (leaf 7) (ask 100 (leaf 7) (leaf 5))))

def part4_582 : Tree :=
  (ask 18 (ask 88 (leaf 7) (ask 93 (leaf 7) (leaf 5))) (ask 93 (ask 128 (leaf 7) (leaf 5)) (leaf 5)))

def part4_583 : Tree :=
  (ask 30 (ask 32 (ask 51 (leaf 7) (ask 86 (leaf 7) (leaf 5))) (ask 67 (leaf 7) (leaf 5))) (ask 65 (leaf 7) (leaf 5)))

def part4_584 : Tree :=
  (ask 24 (ask 29 (ask 34 (ask 18 part4_583 part4_452) (leaf 7)) (leaf 7)) (leaf 7))

def part4_585 : Tree :=
  (ask 86 (leaf 7) (ask 191 (leaf 7) (ask 5 (leaf 5) (leaf 3))))

def part4_586 : Tree :=
  (ask 46 (ask 81 (leaf 7) (leaf 5)) (leaf 5))

def part4_587 : Tree :=
  (ask 30 (ask 32 (ask 44 (leaf 7) (ask 79 (leaf 7) (leaf 5))) (ask 67 (leaf 7) (leaf 5))) (ask 65 (leaf 7) (leaf 5)))

def part4_588 : Tree :=
  (ask 8 (ask 13 (ask 33 (ask 11 part4_587 part4_355) (leaf 7)) (leaf 7)) (leaf 7))

def part4_589 : Tree :=
  (ask 144 (leaf 7) (ask 3 (leaf 5) (leaf 3)))

def part4_590 : Tree :=
  (ask 9 (ask 11 (ask 23 (ask 30 part4_579 part4_580) (ask 58 part4_581 part4_582)) (ask 116 (ask 19 part4_584 (leaf 7)) (ask 51 part4_585 part4_586))) (ask 114 (ask 23 (ask 3 part4_588 (leaf 7)) (ask 18 (leaf 7) part4_4)) (ask 74 (ask 39 (leaf 7) part4_589) (ask 39 part4_450 (leaf 5)))))

def part4_591 : Tree :=
  (ask 18 (ask 30 (ask 32 (leaf 7) (ask 67 (leaf 7) (leaf 5))) (ask 65 (leaf 7) (leaf 5))) (ask 88 (leaf 7) (leaf 5)))

def part4_592 : Tree :=
  (ask 51 (leaf 7) (leaf 5))

def part4_593 : Tree :=
  (ask 24 (ask 29 (ask 34 (ask 11 part4_591 part4_592) (leaf 7)) (leaf 7)) (leaf 7))

def part4_594 : Tree :=
  (ask 44 (leaf 7) (leaf 5))

def part4_595 : Tree :=
  (ask 205 (leaf 7) (ask 1 (leaf 5) (leaf 3)))

def part4_596 : Tree :=
  (ask 60 (leaf 7) (leaf 5))

def part4_597 : Tree :=
  (ask 35 (ask 130 (ask 9 (ask 19 part4_593 (leaf 7)) (ask 39 (leaf 7) part4_594)) (ask 30 (ask 100 (leaf 7) part4_595) (ask 65 part4_63 (leaf 5)))) (ask 30 (ask 65 (ask 70 (leaf 7) part4_596) (ask 60 part4_495 (leaf 5))) (ask 60 (ask 65 part4_495 (leaf 5)) (leaf 5))))

def part4_598 : Tree :=
  (ask 5 (ask 12 (ask 26 (ask 33 (leaf 7) part4_37) (ask 61 (leaf 7) part4_10)) (ask 37 (leaf 7) (ask 47 (leaf 7) (leaf 5)))) (ask 30 (leaf 7) (ask 100 (leaf 7) (leaf 5))))

def part4_599 : Tree :=
  (ask 35 (leaf 7) (ask 8 (leaf 5) (leaf 3)))

end TetraStereo.Combinatorics.Universal.Recover.Adaptive
