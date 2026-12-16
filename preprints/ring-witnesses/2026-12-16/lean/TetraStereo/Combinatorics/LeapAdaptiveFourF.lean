import TetraStereo.Combinatorics.LeapAdaptiveFourE

/-! # Subtrees for the four-error query strategy, part 6 -/
namespace TetraStereo.Combinatorics.Universal.Recover.Adaptive
open Tree

def part4_3000 : Tree :=
  (ask 51 (ask 6 (leaf 5) (leaf 2)) (ask 14 (leaf 7) (ask 42 (leaf 5) (leaf 7))))

def part4_3001 : Tree :=
  (ask 184 (leaf 3) (ask 121 (ask 11 (leaf 5) (leaf 3)) (ask 142 (leaf 5) (leaf 7))))

def part4_3002 : Tree :=
  (ask 177 (leaf 5) (ask 184 (leaf 3) (ask 14 (leaf 7) (ask 42 (leaf 5) (leaf 7)))))

def part4_3003 : Tree :=
  (ask 1 (leaf 7) (ask 22 (leaf 5) (leaf 7)))

def part4_3004 : Tree :=
  (ask 51 (ask 156 (ask 11 (leaf 5) (leaf 3)) (ask 9 (leaf 2) (leaf 7))) (ask 30 (ask 65 (leaf 5) (leaf 7)) (ask 58 (ask 93 (leaf 5) (leaf 7)) (ask 177 part4_3003 (leaf 7)))))

def part4_3005 : Tree :=
  (ask 121 (leaf 5) (ask 156 (leaf 5) (leaf 7)))

def part4_3006 : Tree :=
  (ask 51 (leaf 5) (ask 121 (leaf 5) (leaf 7)))

def part4_3007 : Tree :=
  (ask 30 (ask 135 (ask 5 (leaf 5) (leaf 3)) (leaf 7)) (ask 58 (ask 163 (ask 8 (leaf 5) (leaf 3)) (leaf 7)) (ask 51 (ask 121 (leaf 5) (leaf 7)) (ask 107 part4_2996 (leaf 7)))))

def part4_3008 : Tree :=
  (ask 93 (ask 10 (leaf 7) (ask 115 (leaf 7) (ask 13 (leaf 5) (leaf 3)))) (leaf 7))

def part4_3009 : Tree :=
  (ask 198 (ask 58 (ask 13 (leaf 5) (ask 28 (leaf 5) (leaf 3))) (ask 9 (leaf 3) (ask 93 part4_59 (leaf 7)))) (ask 51 (ask 156 (ask 1 (leaf 5) (leaf 3)) (ask 9 (leaf 2) (leaf 7))) (ask 30 (ask 65 (leaf 5) (leaf 7)) (ask 58 part4_1410 part4_2985))))

def part4_3010 : Tree :=
  (ask 177 (leaf 5) (leaf 7))

def part4_3011 : Tree :=
  (ask 142 (ask 107 (leaf 5) (ask 177 (leaf 5) (leaf 7))) (ask 65 (ask 170 (ask 10 (leaf 5) (leaf 3)) (leaf 7)) (ask 51 (ask 86 (leaf 5) (leaf 7)) (ask 107 part4_3010 (leaf 7)))))

def part4_3012 : Tree :=
  (ask 100 (leaf 5) (leaf 7))

def part4_3013 : Tree :=
  (ask 156 (leaf 5) (leaf 7))

def part4_3014 : Tree :=
  (ask 114 (leaf 5) (leaf 7))

def part4_3015 : Tree :=
  (ask 21 (ask 86 (ask 121 (leaf 5) (leaf 7)) (leaf 7)) (ask 28 (ask 58 (ask 93 (leaf 5) (leaf 7)) (leaf 7)) (ask 30 (ask 65 part4_3012 (leaf 7)) (ask 107 part4_1423 (leaf 7)))))

def part4_3016 : Tree :=
  (ask 45 (ask 65 (ask 30 (leaf 5) (ask 100 (leaf 5) (leaf 7))) (ask 66 (ask 51 part4_314 (leaf 7)) (ask 30 part4_3012 (leaf 7)))) (ask 51 (ask 86 (ask 121 (leaf 5) part4_3013) (ask 121 part4_3013 (leaf 7))) (ask 9 (ask 44 part4_3014 (leaf 7)) (ask 14 (leaf 7) part4_3015))))

def part4_3017 : Tree :=
  (ask 37 (ask 107 (ask 142 (ask 12 (leaf 5) part4_2999) (ask 177 part4_2906 part4_3000)) (ask 16 (ask 51 part4_2042 part4_3001) (ask 142 part4_3002 part4_3004))) (ask 16 (ask 86 (ask 51 (leaf 5) part4_3005) (ask 191 part4_3006 part4_3007)) (ask 3 (ask 94 part4_3008 part4_3009) (ask 17 part4_3011 part4_3016))))

def part4_3018 : Tree :=
  (ask 2 (ask 30 (ask 79 (ask 16 part4_2863 part4_2873) (ask 184 part4_2885 part4_2897)) (ask 29 (ask 15 part4_2910 part4_2917) (ask 162 part4_2923 part4_2936))) (ask 72 (ask 32 (ask 74 part4_2944 part4_2953) (ask 137 part4_2959 part4_2968)) (ask 79 (ask 65 part4_2974 part4_2987) (ask 23 part4_2998 part4_3017))))

def part4_3019 : Tree :=
  (ask 93 (ask 23 (ask 37 (ask 44 part4_49 part4_55) (ask 72 (leaf 7) (leaf 5))) (ask 128 (leaf 7) (ask 5 (leaf 5) (leaf 3)))) (ask 23 (ask 58 (leaf 7) (leaf 5)) (leaf 5)))

def part4_3020 : Tree :=
  (ask 44 (ask 93 (ask 79 (leaf 7) (leaf 5)) (ask 12 (leaf 5) (leaf 3))) (leaf 5))

def part4_3021 : Tree :=
  (ask 72 (ask 9 (ask 23 (ask 65 (leaf 7) (leaf 5)) (leaf 5)) (ask 12 (leaf 5) (leaf 3))) (leaf 3))

def part4_3022 : Tree :=
  (ask 6 (leaf 5) (ask 12 (leaf 5) (ask 10 (leaf 3) (leaf 2))))

def part4_3023 : Tree :=
  (ask 30 (ask 44 (ask 37 (leaf 7) (leaf 5)) (ask 5 (leaf 5) (leaf 3))) (ask 18 (leaf 5) (ask 10 (leaf 3) (leaf 2))))

def part4_3024 : Tree :=
  (ask 26 (leaf 5) (ask 56 (leaf 5) (ask 10 (leaf 3) (leaf 2))))

def part4_3025 : Tree :=
  (ask 2 (ask 23 (ask 30 (ask 79 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5)) (ask 6 (leaf 5) (leaf 2)))

def part4_3026 : Tree :=
  (ask 6 (ask 26 (leaf 5) (ask 36 (leaf 5) (leaf 2))) (ask 26 (ask 36 (leaf 5) (leaf 2)) (leaf 2)))

def part4_3027 : Tree :=
  (ask 36 (leaf 5) (ask 66 (leaf 5) (ask 2 (leaf 3) (leaf 2))))

def part4_3028 : Tree :=
  (ask 26 (ask 36 (leaf 5) (leaf 2)) (leaf 2))

def part4_3029 : Tree :=
  (ask 184 (ask 2 (ask 30 (ask 9 part4_3019 part4_3020) (ask 170 part4_3021 part4_3022)) (ask 142 (ask 23 part4_3023 part4_1330) (ask 46 part4_3024 part4_2741))) (ask 86 (ask 9 (ask 44 part4_3025 part4_3026) (ask 6 (leaf 5) part4_3027)) (ask 46 (ask 76 part4_3024 part4_2741) (ask 6 part4_3028 (leaf 2)))))

def part4_3030 : Tree :=
  (ask 109 (ask 24 (ask 17 (ask 60 (leaf 7) (leaf 5)) (ask 8 (leaf 5) (leaf 3))) (ask 18 (leaf 5) (ask 10 (leaf 3) (leaf 2)))) (leaf 5))

def part4_3031 : Tree :=
  (ask 10 (ask 34 (leaf 3) (ask 18 (leaf 5) (ask 22 (leaf 3) (leaf 2)))) (ask 28 (ask 6 (leaf 5) (ask 22 (leaf 3) (leaf 2))) (leaf 2)))

def part4_3032 : Tree :=
  (ask 76 (ask 6 (leaf 5) (ask 10 (leaf 3) (leaf 2))) (leaf 2))

def part4_3033 : Tree :=
  (ask 58 (leaf 3) (ask 6 (leaf 5) (ask 10 (leaf 3) (leaf 2))))

def part4_3034 : Tree :=
  (ask 76 (ask 6 (leaf 5) (ask 36 (leaf 5) (ask 10 (leaf 3) (leaf 2)))) (ask 6 (ask 26 (leaf 5) (leaf 2)) (leaf 2)))

def part4_3035 : Tree :=
  (ask 178 (leaf 3) (ask 136 (ask 6 (leaf 5) (leaf 3)) (ask 18 (leaf 7) (leaf 2))))

def part4_3036 : Tree :=
  (ask 58 (ask 18 (leaf 5) (ask 10 (leaf 3) (leaf 2))) (leaf 2))

def part4_3037 : Tree :=
  (ask 34 (leaf 3) (ask 30 (leaf 5) (ask 10 (leaf 3) (leaf 2))))

def part4_3038 : Tree :=
  (ask 165 (leaf 2) (ask 11 (ask 6 (leaf 5) (ask 2 (leaf 3) (leaf 2))) (ask 67 (ask 12 (leaf 5) (leaf 3)) (leaf 7))))

def part4_3039 : Tree :=
  (ask 46 (ask 3 (ask 136 (ask 186 part4_3030 part4_3031) (ask 28 part4_3032 (leaf 2))) (ask 94 (ask 28 (leaf 3) part4_3033) (ask 171 part4_3034 part4_3035))) (ask 39 (ask 10 (ask 22 part4_2699 (leaf 2)) (leaf 2)) (ask 123 (ask 28 part4_3036 (leaf 2)) (ask 130 part4_3037 part4_3038))))

def part4_3040 : Tree :=
  (ask 44 (ask 23 (ask 51 (leaf 7) (leaf 5)) (leaf 5)) (ask 10 (leaf 5) (leaf 2)))

def part4_3041 : Tree :=
  (ask 8 (ask 12 (leaf 3) (leaf 2)) (leaf 2))

def part4_3042 : Tree :=
  (ask 20 (ask 26 (leaf 3) (leaf 2)) (leaf 2))

def part4_3043 : Tree :=
  (ask 22 (ask 28 (ask 34 (leaf 3) (leaf 2)) (leaf 2)) (leaf 2))

def part4_3044 : Tree :=
  (ask 6 (ask 12 (ask 18 (leaf 3) (leaf 2)) (leaf 2)) (leaf 2))

def part4_3045 : Tree :=
  (ask 23 (ask 8 (ask 18 (leaf 5) (leaf 2)) (leaf 2)) (ask 51 (ask 6 (leaf 5) (leaf 2)) (ask 30 (leaf 5) (ask 44 (leaf 5) (leaf 7)))))

def part4_3046 : Tree :=
  (ask 2 (ask 72 (ask 142 (ask 30 part4_3040 part4_1403) (ask 6 part4_3041 (leaf 2))) (ask 8 (ask 14 part4_3042 (leaf 2)) (leaf 2))) (ask 107 (leaf 2) (ask 37 (ask 10 part4_3043 (leaf 2)) (ask 177 part4_3044 part4_3045))))

def part4_3047 : Tree :=
  (ask 106 (ask 6 (leaf 5) (ask 10 (leaf 3) (leaf 2))) (leaf 2))

def part4_3048 : Tree :=
  (ask 28 (leaf 3) (ask 30 (leaf 5) (ask 10 (leaf 3) (leaf 2))))

def part4_3049 : Tree :=
  (ask 135 (leaf 2) (ask 37 (ask 10 (leaf 3) (ask 2 (leaf 5) (leaf 2))) (ask 2 (leaf 3) (leaf 7))))

def part4_3050 : Tree :=
  (ask 56 (ask 6 (leaf 5) (ask 2 (leaf 3) (leaf 2))) (leaf 2))

def part4_3051 : Tree :=
  (ask 23 (ask 8 (leaf 5) (leaf 2)) (ask 2 (leaf 5) (ask 30 (leaf 5) (ask 86 (leaf 5) (leaf 7)))))

def part4_3052 : Tree :=
  (ask 8 (ask 18 (leaf 5) (ask 48 (leaf 5) (ask 2 (leaf 3) (leaf 2)))) (ask 18 (ask 28 (leaf 5) (leaf 2)) (leaf 2)))

def part4_3053 : Tree :=
  (ask 44 (leaf 3) (ask 65 (ask 30 (leaf 5) (ask 2 (leaf 3) (leaf 2))) (ask 2 (leaf 5) (ask 58 (leaf 5) (leaf 7)))))

def part4_3054 : Tree :=
  (ask 72 (leaf 5) (ask 205 (ask 30 (leaf 5) (ask 10 (leaf 3) (leaf 2))) (ask 2 (leaf 5) (leaf 7))))

def part4_3055 : Tree :=
  (ask 30 (ask 65 (leaf 5) (ask 100 (leaf 5) (leaf 7))) (ask 2 (ask 107 (ask 12 (leaf 5) (leaf 3)) (leaf 7)) (ask 58 (ask 93 (leaf 5) (leaf 7)) (ask 65 part4_3012 part4_1431))))

def part4_3056 : Tree :=
  (ask 79 (ask 51 (ask 46 (ask 76 part4_3047 (leaf 2)) (leaf 2)) (ask 93 (ask 28 part4_3036 (leaf 2)) (ask 100 part4_3048 part4_3049))) (ask 51 (ask 149 (ask 26 part4_3050 (leaf 2)) (ask 121 part4_3026 part4_3051)) (ask 23 (ask 93 part4_3052 part4_3053) (ask 37 part4_3054 part4_3055))))

def part4_3057 : Tree :=
  (ask 40 (ask 15 (ask 8 (ask 12 part4_222 (leaf 5)) (leaf 5)) (ask 6 (leaf 5) (leaf 3))) (ask 16 (leaf 5) (ask 46 (leaf 5) (ask 2 (leaf 3) (leaf 2)))))

def part4_3058 : Tree :=
  (ask 2 (ask 20 (leaf 3) (ask 12 (leaf 5) (ask 8 (leaf 3) (leaf 2)))) (ask 56 (ask 6 (leaf 5) (ask 8 (leaf 3) (leaf 2))) (leaf 2)))

def part4_3059 : Tree :=
  (ask 36 (ask 50 (leaf 7) (ask 6 (leaf 5) (leaf 2))) (leaf 2))

def part4_3060 : Tree :=
  (ask 6 (leaf 5) (ask 36 (leaf 5) (ask 2 (leaf 3) (leaf 2))))

def part4_3061 : Tree :=
  (ask 16 (ask 36 (leaf 5) (leaf 2)) (leaf 2))

def part4_3062 : Tree :=
  (ask 26 (leaf 5) (ask 46 (leaf 5) (leaf 2)))

def part4_3063 : Tree :=
  (ask 66 (leaf 5) (ask 96 (leaf 5) (ask 10 (leaf 3) (leaf 2))))

def part4_3064 : Tree :=
  (ask 6 (leaf 5) (ask 66 (leaf 5) (ask 2 (leaf 3) (leaf 2))))

def part4_3065 : Tree :=
  (ask 15 (leaf 2) (ask 1 (ask 6 (leaf 5) (leaf 2)) (ask 8 (leaf 5) (ask 22 (leaf 5) (leaf 7)))))

def part4_3066 : Tree :=
  (ask 29 (ask 26 (ask 5 (ask 36 part4_3057 part4_3058) (ask 6 (leaf 5) part4_3027)) (ask 176 (ask 15 part4_3059 part4_3060) (ask 6 part4_3061 (leaf 2)))) (ask 36 (ask 6 (leaf 5) (ask 16 (leaf 5) part4_3062)) (ask 106 (ask 6 (leaf 5) part4_3063) (ask 176 part4_3064 part4_3065))))

def part4_3067 : Tree :=
  (ask 31 (leaf 5) (leaf 3))

def part4_3068 : Tree :=
  (ask 19 (ask 12 (leaf 7) (leaf 2)) (ask 1 (leaf 5) (leaf 3)))

def part4_3069 : Tree :=
  (ask 11 (ask 1 (leaf 5) (leaf 3)) (ask 18 (ask 13 (leaf 5) (leaf 3)) (ask 32 (leaf 5) (leaf 7))))

def part4_3070 : Tree :=
  (ask 8 (leaf 3) (ask 14 (leaf 3) (leaf 2)))

def part4_3071 : Tree :=
  (ask 2 (ask 8 (leaf 3) (ask 14 (leaf 3) (leaf 2))) (ask 8 (ask 14 (leaf 3) (leaf 2)) (leaf 2)))

def part4_3072 : Tree :=
  (ask 11 (ask 6 (leaf 5) (ask 2 (leaf 3) (leaf 2))) (ask 18 (leaf 5) (ask 32 (leaf 5) (ask 39 (leaf 5) (leaf 7)))))

def part4_3073 : Tree :=
  (ask 6 (leaf 5) (ask 21 (leaf 5) (leaf 3)))

def part4_3074 : Tree :=
  (ask 16 (leaf 5) (leaf 7))

def part4_3075 : Tree :=
  (ask 74 (leaf 3) (ask 53 (ask 28 (leaf 5) (ask 2 (leaf 3) (leaf 2))) (ask 32 (leaf 5) (ask 9 (leaf 7) part4_3074))))

def part4_3076 : Tree :=
  (ask 67 (leaf 5) (ask 53 (ask 13 (leaf 5) (leaf 3)) (ask 137 (leaf 5) (leaf 7))))

def part4_3077 : Tree :=
  (ask 18 (ask 53 (leaf 5) (ask 88 (leaf 5) (leaf 7))) (ask 46 (ask 5 (leaf 7) (ask 26 (leaf 5) (leaf 7))) (ask 53 (ask 88 (leaf 5) (leaf 7)) (ask 67 part4_2804 (leaf 7)))))

def part4_3078 : Tree :=
  (ask 186 (ask 46 (ask 1 (leaf 5) (ask 16 (leaf 5) part4_3067)) (ask 5 (ask 74 (leaf 3) part4_3068) (ask 61 (leaf 5) part4_3069))) (ask 179 (ask 200 (ask 2 (leaf 3) part4_3070) (ask 95 part4_3071 part4_3072)) (ask 11 (ask 46 part4_3073 part4_3075) (ask 32 part4_3076 part4_3077))))

def part4_3079 : Tree :=
  (ask 18 (ask 24 (leaf 3) (leaf 2)) (leaf 2))

def part4_3080 : Tree :=
  (ask 11 (ask 6 (leaf 5) (ask 2 (leaf 3) (leaf 2))) (ask 18 (leaf 5) (ask 74 (leaf 5) (leaf 7))))

def part4_3081 : Tree :=
  (ask 36 (ask 16 (leaf 5) (ask 12 (leaf 3) (leaf 2))) (leaf 2))

def part4_3082 : Tree :=
  (ask 6 (ask 16 (leaf 5) (ask 26 (leaf 5) (leaf 2))) (ask 16 (ask 26 (leaf 5) (leaf 2)) (leaf 2)))

def part4_3083 : Tree :=
  (ask 53 (ask 8 (leaf 5) (leaf 2)) (ask 32 (leaf 5) (ask 46 (leaf 5) (ask 74 (leaf 5) (leaf 7)))))

def part4_3084 : Tree :=
  (ask 18 (ask 8 (leaf 5) (ask 38 (leaf 5) (ask 6 (leaf 3) (leaf 2)))) (ask 8 (ask 28 (leaf 5) (leaf 2)) (leaf 2)))

def part4_3085 : Tree :=
  (ask 60 (leaf 3) (ask 207 (ask 2 (leaf 5) (ask 6 (leaf 3) (leaf 2))) (ask 18 (leaf 5) (ask 74 (leaf 5) (leaf 7)))))

def part4_3086 : Tree :=
  (ask 32 (leaf 5) (ask 109 (ask 14 (leaf 5) (ask 10 (leaf 3) (leaf 2))) (ask 137 (leaf 5) (leaf 7))))

def part4_3087 : Tree :=
  (ask 151 (leaf 5) (leaf 7))

def part4_3088 : Tree :=
  (ask 74 (ask 109 (leaf 5) (ask 144 (leaf 5) (leaf 7))) (ask 18 (ask 53 (leaf 5) (ask 60 (leaf 3) (leaf 7))) (ask 32 (ask 137 (leaf 5) (leaf 7)) (ask 46 part4_3087 part4_2814))))

def part4_3089 : Tree :=
  (ask 95 (ask 165 (ask 6 (ask 12 part4_3079 (leaf 2)) (leaf 2)) (ask 67 (ask 2 part4_1403 (leaf 2)) (ask 207 (leaf 2) part4_3080))) (ask 11 (ask 165 (ask 6 part4_3081 (leaf 2)) (ask 151 part4_3082 part4_3083)) (ask 123 (ask 53 part4_3084 part4_3085) (ask 67 part4_3086 part4_3088))))

def part4_3090 : Tree :=
  (ask 6 (leaf 5) (ask 26 (leaf 5) (ask 36 (leaf 5) (leaf 2))))

def part4_3091 : Tree :=
  (ask 46 (ask 6 (leaf 5) (ask 36 (leaf 5) (ask 10 (leaf 3) (leaf 2)))) (ask 86 (ask 30 (leaf 7) (ask 6 (leaf 5) (leaf 2))) (leaf 2)))

def part4_3092 : Tree :=
  (ask 6 (ask 26 (ask 36 (leaf 5) (leaf 2)) (leaf 2)) (leaf 2))

def part4_3093 : Tree :=
  (ask 186 (leaf 5) (leaf 7))

def part4_3094 : Tree :=
  (ask 5 (ask 26 (ask 110 (ask 12 (leaf 7) (leaf 3)) (ask 6 (leaf 5) (leaf 2))) (leaf 2)) (ask 46 (leaf 5) (ask 53 (ask 8 (leaf 5) (leaf 2)) (ask 32 (leaf 5) part4_3093))))

def part4_3095 : Tree :=
  (ask 14 (ask 3 (ask 13 (leaf 5) (leaf 3)) (leaf 3)) (ask 18 (leaf 5) (ask 48 (leaf 5) (ask 2 (leaf 3) (leaf 2)))))

def part4_3096 : Tree :=
  (ask 109 (leaf 2) (ask 137 (ask 22 (leaf 5) (ask 2 (leaf 3) (leaf 2))) (ask 18 (leaf 5) (ask 46 (leaf 5) (leaf 7)))))

def part4_3097 : Tree :=
  (ask 172 (leaf 5) (ask 32 (ask 22 (leaf 5) (leaf 3)) (ask 46 (leaf 5) (ask 67 (leaf 2) (leaf 7)))))

def part4_3098 : Tree :=
  (ask 2 (leaf 7) (ask 16 (leaf 5) (leaf 7)))

def part4_3099 : Tree :=
  (ask 46 (ask 186 (leaf 5) (ask 5 (leaf 7) (ask 26 (leaf 5) (leaf 7)))) (ask 18 (ask 88 (leaf 5) (leaf 7)) (ask 32 (ask 67 (leaf 5) (leaf 7)) (ask 186 part4_3098 (leaf 7)))))

def part4_3100 : Tree :=
  (ask 12 (leaf 5) (ask 27 (leaf 5) (ask 42 (leaf 5) (leaf 3))))

def part4_3101 : Tree :=
  (ask 137 (ask 2 (leaf 5) (ask 12 (leaf 5) (leaf 2))) (ask 18 (leaf 5) (ask 207 (leaf 5) (leaf 7))))

def part4_3102 : Tree :=
  (ask 64 (ask 46 (ask 8 (ask 15 (leaf 7) (leaf 3)) (leaf 3)) (ask 8 (leaf 7) (ask 50 (leaf 7) part4_2444))) (ask 109 (ask 10 (ask 16 (leaf 3) (leaf 2)) (leaf 2)) (ask 53 (ask 8 (leaf 5) (leaf 2)) (ask 46 (leaf 5) part4_2804))))

def part4_3103 : Tree :=
  (ask 43 (ask 158 (leaf 5) (ask 193 (ask 8 (leaf 5) part4_2444) (ask 137 (leaf 5) (leaf 7)))) (ask 137 (ask 172 (leaf 5) (ask 207 (leaf 5) (leaf 7))) (ask 18 (ask 53 (leaf 5) (leaf 7)) (ask 172 part4_2966 (leaf 7)))))

def part4_3104 : Tree :=
  (ask 88 (leaf 5) (ask 123 (leaf 5) (ask 158 (leaf 5) (leaf 7))))

def part4_3105 : Tree :=
  (ask 158 (ask 88 (leaf 5) (ask 123 (leaf 5) (leaf 7))) (ask 123 (ask 88 (leaf 5) (ask 60 (leaf 3) (leaf 7))) (ask 32 (ask 137 (leaf 5) (leaf 7)) (ask 46 part4_3087 (leaf 7)))))

def part4_3106 : Tree :=
  (ask 53 (leaf 2) (leaf 7))

def part4_3107 : Tree :=
  (ask 53 (ask 88 (leaf 5) (leaf 7)) (leaf 7))

def part4_3108 : Tree :=
  (ask 120 (ask 46 (ask 29 (leaf 7) (ask 64 (leaf 7) (leaf 5))) (leaf 7)) (ask 186 (ask 46 (leaf 5) (ask 151 (leaf 5) (leaf 7))) (ask 151 (ask 46 part4_211 part4_3106) (ask 32 part4_2804 part4_3107))))

def part4_3109 : Tree :=
  (ask 172 (leaf 5) (leaf 7))

def part4_3110 : Tree :=
  (ask 9 (ask 74 (ask 109 (leaf 5) (leaf 7)) (leaf 7)) (ask 16 (ask 46 (ask 151 (leaf 5) (leaf 7)) (leaf 7)) (ask 53 (ask 88 part4_2835 (leaf 7)) (ask 60 part4_1344 (leaf 7)))))

def part4_3111 : Tree :=
  (ask 8 (ask 88 (ask 53 (leaf 5) (ask 123 (leaf 5) (leaf 7))) (ask 32 (ask 137 part4_1443 (leaf 7)) (ask 53 part4_2835 (leaf 7)))) (ask 22 (ask 32 (ask 137 (leaf 5) part4_3109) (ask 137 part4_3109 (leaf 7))) (ask 32 (ask 137 part4_3109 (leaf 7)) (ask 2 (leaf 7) part4_3110))))

def part4_3112 : Tree :=
  (ask 11 (ask 151 (ask 16 (ask 186 part4_3090 part4_3091) (ask 165 part4_3092 part4_3094)) (ask 53 (ask 158 part4_3095 part4_3096) (ask 137 part4_3097 part4_3099))) (ask 67 (ask 32 (ask 172 part4_3100 part4_3101) (ask 1 part4_3102 part4_3103)) (ask 18 (ask 53 part4_3104 part4_3105) (ask 1 part4_3108 part4_3111))))

def part4_3113 : Tree :=
  (ask 21 (ask 42 (ask 14 (ask 70 (leaf 7) (leaf 5)) (leaf 5)) (ask 6 (leaf 5) (ask 10 (leaf 3) (leaf 2)))) (ask 3 (ask 33 (leaf 5) (leaf 3)) (leaf 3)))

def part4_3114 : Tree :=
  (ask 8 (ask 48 (leaf 5) (ask 78 (leaf 5) (ask 2 (leaf 3) (leaf 2)))) (ask 38 (ask 48 (leaf 5) (leaf 2)) (leaf 2)))

def part4_3115 : Tree :=
  (ask 78 (leaf 5) (ask 108 (leaf 5) (ask 2 (leaf 3) (leaf 2))))

def part4_3116 : Tree :=
  (ask 108 (leaf 5) (ask 138 (leaf 5) (ask 10 (leaf 3) (leaf 2))))

def part4_3117 : Tree :=
  (ask 48 (ask 20 (ask 6 (leaf 7) (ask 3 (leaf 5) (leaf 3))) (leaf 5)) (ask 46 (leaf 3) (ask 56 (ask 21 (leaf 7) (leaf 3)) (ask 8 (leaf 5) (leaf 2)))))

def part4_3118 : Tree :=
  (ask 3 (leaf 5) (ask 33 (leaf 5) (ask 48 (leaf 5) (leaf 3))))

def part4_3119 : Tree :=
  (ask 48 (ask 78 (leaf 5) (ask 108 (leaf 5) (ask 2 (leaf 3) (leaf 2)))) (ask 22 (ask 10 (leaf 3) (ask 12 (leaf 5) part4_1551)) (ask 8 (ask 78 (leaf 5) part4_2444) (leaf 2))))

def part4_3120 : Tree :=
  (ask 33 (ask 10 (leaf 3) (ask 48 (leaf 5) (ask 2 (leaf 3) (leaf 2)))) (leaf 3))

def part4_3121 : Tree :=
  (ask 165 (leaf 2) (ask 158 (ask 3 (leaf 5) (leaf 3)) (ask 14 (leaf 7) (leaf 2))))

def part4_3122 : Tree :=
  (ask 74 (ask 21 (ask 42 (leaf 7) (leaf 3)) (leaf 3)) (ask 84 (leaf 7) (ask 158 (ask 3 (leaf 5) (leaf 3)) (ask 14 (leaf 7) (leaf 2)))))

def part4_3123 : Tree :=
  (ask 158 (ask 48 (leaf 5) (ask 78 (leaf 5) (ask 2 (leaf 3) (leaf 2)))) (ask 165 (leaf 2) (ask 67 (ask 12 (leaf 5) part4_2444) (ask 193 (leaf 5) (leaf 7)))))

def part4_3124 : Tree :=
  (ask 18 (ask 35 (ask 49 (ask 56 part4_3113 part4_3114) (ask 48 (leaf 5) part4_3115)) (ask 48 (leaf 5) (ask 78 (leaf 5) part4_3116))) (ask 88 (ask 168 (ask 49 part4_3117 part4_3118) (ask 3 part4_3119 part4_3120)) (ask 39 (ask 98 part4_3121 (leaf 2)) (ask 56 part4_3122 part4_3123))))

def part4_3125 : Tree :=
  (ask 68 (ask 18 (leaf 5) (ask 2 (leaf 3) (leaf 2))) (leaf 2))

def part4_3126 : Tree :=
  (ask 2 (ask 10 (ask 8 (leaf 3) (leaf 2)) (leaf 2)) (leaf 2))

def part4_3127 : Tree :=
  (ask 15 (ask 8 (ask 30 (leaf 5) (ask 10 (leaf 3) (leaf 2))) (leaf 2)) (ask 3 (ask 18 (leaf 5) (ask 2 (leaf 3) (leaf 2))) (leaf 3)))

def part4_3128 : Tree :=
  (ask 8 (ask 18 (leaf 5) (ask 48 (leaf 5) (ask 2 (leaf 3) (leaf 2)))) (ask 18 (ask 38 (leaf 5) (leaf 2)) (leaf 2)))

def part4_3129 : Tree :=
  (ask 56 (leaf 3) (ask 35 (ask 30 (leaf 5) (ask 2 (leaf 3) (leaf 2))) (ask 42 (leaf 5) (ask 98 (leaf 5) (leaf 7)))))

def part4_3130 : Tree :=
  (ask 14 (leaf 3) (leaf 2))

def part4_3131 : Tree :=
  (ask 18 (ask 48 (leaf 5) (ask 78 (leaf 5) (ask 2 (leaf 3) (leaf 2)))) (ask 2 (ask 14 (leaf 3) (ask 12 (leaf 5) part4_634)) (ask 38 (ask 48 (leaf 5) part4_3130) (leaf 2))))

def part4_3132 : Tree :=
  (ask 38 (ask 68 (ask 18 (leaf 5) (ask 2 (leaf 3) (leaf 2))) (leaf 2)) (leaf 2))

def part4_3133 : Tree :=
  (ask 8 (leaf 5) (ask 18 (leaf 5) (ask 38 (leaf 5) (leaf 2))))

def part4_3134 : Tree :=
  (ask 98 (ask 18 (leaf 5) (ask 48 (leaf 5) (ask 2 (leaf 3) (leaf 2)))) (ask 105 (leaf 2) (ask 63 (ask 8 (leaf 5) (leaf 2)) (ask 42 (leaf 5) (leaf 7)))))

def part4_3135 : Tree :=
  (ask 140 (leaf 3) (ask 137 (ask 22 (leaf 5) (ask 2 (leaf 3) (leaf 2))) (ask 18 (leaf 5) (ask 39 (leaf 5) (leaf 7)))))

def part4_3136 : Tree :=
  (ask 32 (leaf 5) (leaf 7))

def part4_3137 : Tree :=
  (ask 20 (ask 32 (ask 13 (ask 6 (leaf 7) (leaf 3)) (leaf 3)) (ask 34 (leaf 7) (ask 76 (leaf 7) part4_1551))) (ask 175 (leaf 2) (ask 11 (ask 16 (leaf 5) part4_1551) (ask 18 (leaf 5) part4_3136))))

def part4_3138 : Tree :=
  (ask 137 (ask 172 (leaf 5) (ask 77 (ask 22 (leaf 5) part4_1551) (ask 18 (leaf 5) (leaf 7)))) (ask 18 (ask 88 (leaf 5) (ask 158 (leaf 5) (leaf 7))) (ask 13 (ask 88 (leaf 5) (leaf 7)) (ask 32 part4_1399 (leaf 7)))))

def part4_3139 : Tree :=
  (ask 25 (ask 21 (ask 8 (ask 38 part4_3125 (leaf 2)) (leaf 2)) (ask 91 (ask 9 part4_3126 part4_3127) (ask 63 part4_3128 part4_3129))) (ask 193 (ask 35 (ask 8 part4_3131 part4_3132) (ask 168 part4_3133 part4_3134)) (ask 74 (ask 200 (leaf 3) part4_3135) (ask 41 part4_3137 part4_3138))))

def part4_3140 : Tree :=
  (ask 6 (ask 21 (leaf 5) (leaf 3)) (leaf 3))

def part4_3141 : Tree :=
  (ask 32 (ask 12 (leaf 5) (leaf 3)) (ask 88 (ask 3 (leaf 5) (leaf 3)) (ask 39 (leaf 5) (leaf 7))))

def part4_3142 : Tree :=
  (ask 56 (leaf 3) (ask 12 (leaf 5) (ask 2 (leaf 3) (leaf 2))))

def part4_3143 : Tree :=
  (ask 26 (leaf 3) (ask 18 (leaf 5) (ask 2 (leaf 3) (leaf 2))))

def part4_3144 : Tree :=
  (ask 207 (leaf 2) (ask 25 (ask 30 (leaf 5) (ask 10 (leaf 3) (leaf 2))) (ask 179 (ask 9 (leaf 5) (leaf 3)) (leaf 7))))

def part4_3145 : Tree :=
  (ask 12 (ask 27 (leaf 5) (ask 42 (leaf 5) (leaf 3))) (ask 27 (ask 42 (leaf 5) (leaf 3)) (leaf 3)))

def part4_3146 : Tree :=
  (ask 46 (leaf 3) (ask 109 (ask 24 (leaf 5) (ask 10 (leaf 3) (leaf 2))) (ask 18 (leaf 5) (ask 137 (leaf 5) (leaf 7)))))

def part4_3147 : Tree :=
  (ask 88 (ask 3 (leaf 5) (ask 18 (leaf 5) (leaf 3))) (ask 11 (leaf 3) (ask 179 (ask 9 (leaf 5) (leaf 3)) (ask 18 (leaf 5) (leaf 7)))))

def part4_3148 : Tree :=
  (ask 39 (ask 109 (leaf 5) (ask 144 (leaf 5) (leaf 7))) (ask 32 (ask 137 (ask 12 (leaf 5) (leaf 3)) (leaf 7)) (ask 88 (ask 193 part4_220 (leaf 7)) (ask 109 part4_2821 (leaf 7)))))

def part4_3149 : Tree :=
  (ask 116 (ask 200 (leaf 3) (ask 95 (ask 2 (leaf 3) part4_3070) (ask 11 part4_3140 part4_3141))) (ask 95 (ask 32 (ask 26 (leaf 3) part4_3142) (ask 158 part4_3143 part4_3144)) (ask 67 (ask 32 part4_3145 part4_3146) (ask 158 part4_3147 part4_3148))))

def part4_3150 : Tree :=
  (ask 2 (leaf 5) (leaf 2))

def part4_3151 : Tree :=
  (ask 12 (ask 42 (leaf 5) (ask 72 (leaf 5) (ask 10 (leaf 3) (leaf 2)))) (ask 28 (ask 10 (leaf 3) (ask 40 (leaf 3) part4_622)) (ask 52 (ask 10 (leaf 3) part4_3150) (leaf 2))))

def part4_3152 : Tree :=
  (ask 52 (ask 82 (ask 12 (leaf 5) (ask 10 (leaf 3) (leaf 2))) (leaf 2)) (leaf 2))

def part4_3153 : Tree :=
  (ask 12 (leaf 5) (ask 42 (leaf 5) (ask 72 (leaf 5) (ask 2 (leaf 3) (leaf 2)))))

def part4_3154 : Tree :=
  (ask 172 (ask 12 (leaf 5) (ask 42 (leaf 5) (ask 10 (leaf 3) (leaf 2)))) (ask 39 (leaf 2) (ask 137 (ask 2 (leaf 5) (leaf 2)) (ask 18 (leaf 5) (leaf 7)))))

def part4_3155 : Tree :=
  (ask 25 (ask 10 (leaf 3) (ask 16 (leaf 3) (leaf 2))) (ask 11 (ask 6 (leaf 5) (leaf 3)) (ask 88 (ask 3 (leaf 5) (leaf 3)) (ask 32 (leaf 5) (leaf 7)))))

def part4_3156 : Tree :=
  (ask 95 (ask 8 (ask 14 (leaf 3) (ask 12 (leaf 5) part4_1551)) (ask 2 (ask 12 (leaf 5) part4_3130) (leaf 2))) (ask 32 (ask 12 (leaf 5) (ask 27 (leaf 5) (leaf 3))) (ask 193 (ask 18 (leaf 5) part4_2444) (ask 172 (leaf 5) (leaf 7)))))

def part4_3157 : Tree :=
  (ask 11 (leaf 3) (leaf 7))

def part4_3158 : Tree :=
  (ask 158 (leaf 5) (leaf 7))

def part4_3159 : Tree :=
  (ask 88 (ask 158 (ask 3 (leaf 5) (ask 18 (leaf 5) (leaf 3))) (ask 109 (leaf 3) (ask 193 part4_220 (leaf 7)))) (ask 25 (ask 130 (ask 15 (leaf 5) (leaf 3)) (ask 11 (leaf 2) (leaf 7))) (ask 32 (ask 172 (leaf 5) part4_3157) (ask 18 part4_3158 (leaf 7)))))

def part4_3160 : Tree :=
  (ask 158 (ask 3 (leaf 5) (ask 33 (leaf 5) (leaf 3))) (ask 39 (leaf 2) (ask 9 (leaf 7) (ask 23 (leaf 5) (leaf 7)))))

def part4_3161 : Tree :=
  (ask 129 (ask 38 (ask 10 (leaf 7) (ask 80 (leaf 7) part4_622)) (ask 10 (ask 24 (leaf 7) (leaf 2)) (leaf 2))) (ask 88 (ask 33 (leaf 5) (ask 48 (leaf 5) (leaf 3))) (ask 158 (ask 33 (leaf 5) (leaf 3)) (ask 11 (leaf 2) (leaf 7)))))

def part4_3162 : Tree :=
  (ask 130 (ask 15 (leaf 5) (leaf 3)) (leaf 7))

def part4_3163 : Tree :=
  (ask 88 (ask 158 (leaf 5) (leaf 7)) (leaf 7))

def part4_3164 : Tree :=
  (ask 17 (ask 116 (leaf 3) (ask 137 (ask 14 (leaf 3) part4_3150) (ask 25 (leaf 3) (leaf 7)))) (ask 109 (ask 25 (leaf 3) (ask 46 (leaf 3) (leaf 7))) (ask 11 (ask 116 part4_211 (leaf 7)) (ask 25 part4_3162 part4_3163))))

def part4_3165 : Tree :=
  (ask 11 (leaf 3) (ask 116 (leaf 3) (ask 137 (ask 12 (leaf 5) (leaf 3)) (leaf 7))))

def part4_3166 : Tree :=
  (ask 60 (leaf 5) (leaf 7))

def part4_3167 : Tree :=
  (ask 39 (ask 109 (leaf 5) (leaf 7)) (leaf 7))

def part4_3168 : Tree :=
  (ask 137 (ask 116 (leaf 3) (ask 11 (ask 2 (leaf 3) (leaf 2)) (leaf 7))) (ask 11 (ask 116 (ask 6 (leaf 5) (leaf 3)) (leaf 7)) (ask 18 (ask 88 (leaf 5) (leaf 7)) (ask 25 part4_3166 part4_3167))))

def part4_3169 : Tree :=
  (ask 54 (leaf 7) (ask 27 (leaf 5) (leaf 3)))

def part4_3170 : Tree :=
  (ask 32 (leaf 3) (leaf 7))

def part4_3171 : Tree :=
  (ask 116 (ask 6 (leaf 5) (leaf 3)) (leaf 7))

def part4_3172 : Tree :=
  (ask 18 (ask 88 (leaf 5) (leaf 7)) (ask 25 (ask 60 (leaf 5) (leaf 7)) (ask 32 (ask 137 (leaf 5) (leaf 7)) (leaf 7))))

def part4_3173 : Tree :=
  (ask 9 (ask 32 (ask 114 (leaf 7) (ask 30 (leaf 7) part4_2431)) (leaf 7)) (ask 12 (ask 207 (ask 19 part4_194 (leaf 5)) (ask 32 part4_3169 (leaf 7))) (ask 89 (ask 11 (leaf 3) part4_3170) (ask 11 part4_3171 part4_3172))))

def part4_3174 : Tree :=
  (ask 46 (leaf 5) (leaf 7))

def part4_3175 : Tree :=
  (ask 18 (ask 88 (leaf 5) (leaf 7)) (leaf 7))

def part4_3176 : Tree :=
  (ask 95 (ask 15 (leaf 5) (leaf 3)) (leaf 7))

def part4_3177 : Tree :=
  (ask 95 (leaf 5) (ask 130 (leaf 5) (leaf 7)))

def part4_3178 : Tree :=
  (ask 21 (ask 11 (ask 46 (leaf 5) (leaf 7)) (leaf 7)) (ask 28 (ask 18 (ask 88 (leaf 5) (leaf 7)) (leaf 7)) (ask 32 (ask 137 part4_3109 (leaf 7)) (ask 60 part4_1344 (leaf 7)))))

def part4_3179 : Tree :=
  (ask 16 (ask 186 (ask 11 (leaf 5) (ask 46 (leaf 5) (leaf 7))) (ask 25 (ask 130 part4_508 (leaf 7)) (ask 11 part4_3174 part4_3175))) (ask 23 (ask 18 (ask 88 (leaf 5) part4_3158) (ask 65 part4_3176 part4_3163)) (ask 25 (ask 60 part4_3177 part4_1344) (ask 14 (leaf 7) part4_3178))))

def part4_3180 : Tree :=
  (ask 67 (ask 207 (ask 109 (ask 22 part4_3151 part4_3152) (ask 32 part4_3153 part4_3154)) (ask 46 (ask 130 (leaf 3) part4_3155) (ask 137 part4_3156 part4_3159))) (ask 193 (ask 18 (ask 88 part4_3118 part4_3160) (ask 3 part4_3161 part4_3164)) (ask 179 (ask 32 part4_3165 part4_3168) (ask 2 part4_3173 part4_3179))))

def part4_3181 : Tree :=
  (ask 42 (leaf 5) (ask 57 (leaf 5) (ask 72 (leaf 5) (leaf 3))))

def part4_3182 : Tree :=
  (ask 27 (leaf 5) (ask 57 (leaf 5) (ask 72 (leaf 5) (leaf 3))))

def part4_3183 : Tree :=
  (ask 72 (ask 27 (leaf 5) (ask 57 (leaf 5) (leaf 3))) (ask 27 (ask 132 (leaf 5) (ask 2 (leaf 3) (leaf 2))) (leaf 3)))

def part4_3184 : Tree :=
  (ask 88 (leaf 3) (ask 148 (ask 15 (leaf 7) (leaf 3)) (ask 2 (leaf 5) (leaf 2))))

def part4_3185 : Tree :=
  (ask 22 (ask 12 (leaf 5) (ask 42 (leaf 5) (ask 10 (leaf 3) (leaf 2)))) (ask 2 (ask 12 (leaf 5) (leaf 2)) (leaf 2)))

def part4_3186 : Tree :=
  (ask 92 (leaf 5) (ask 22 (ask 12 (leaf 5) (leaf 3)) (ask 15 (leaf 2) (leaf 7))))

def part4_3187 : Tree :=
  (ask 88 (leaf 3) (ask 67 (ask 12 (leaf 5) (ask 10 (leaf 3) (leaf 2))) (ask 60 (leaf 5) (leaf 7))))

def part4_3188 : Tree :=
  (ask 12 (ask 27 (leaf 5) (ask 42 (leaf 5) (ask 57 (leaf 5) (leaf 3)))) (ask 27 (ask 42 (leaf 5) (ask 57 (leaf 5) (leaf 3))) (ask 42 (ask 57 (leaf 5) (leaf 3)) (leaf 3))))

def part4_3189 : Tree :=
  (ask 8 (ask 57 (ask 15 (leaf 7) (ask 12 (leaf 5) (leaf 3))) (leaf 3)) (ask 57 (leaf 5) (ask 92 (ask 12 (leaf 5) (leaf 3)) (leaf 7))))

def part4_3190 : Tree :=
  (ask 1 (ask 57 (ask 15 (leaf 7) (ask 12 (leaf 5) (leaf 3))) (leaf 3)) (ask 57 (leaf 5) (ask 22 (ask 12 (leaf 5) (leaf 3)) (leaf 7))))

def part4_3191 : Tree :=
  (ask 22 (ask 6 (leaf 7) (ask 27 (leaf 5) (leaf 7))) (leaf 7))

def part4_3192 : Tree :=
  (ask 11 (ask 116 (ask 6 (leaf 5) (leaf 3)) (leaf 7)) (ask 88 (ask 193 (ask 3 (leaf 5) (leaf 3)) (leaf 7)) (ask 39 (ask 74 (leaf 5) (leaf 7)) (ask 1 (leaf 7) part4_3191))))

def part4_3193 : Tree :=
  (ask 207 (ask 32 (ask 12 (ask 27 (leaf 5) part4_3181) (ask 42 part4_3182 part4_3183)) (ask 1 (ask 64 part4_3184 part4_3185) (ask 162 (leaf 5) part4_3186))) (ask 25 (ask 46 (ask 12 part4_2767 (leaf 3)) (ask 32 part4_3145 part4_3187)) (ask 32 (ask 67 part4_3188 part4_3189) (ask 67 part4_3190 part4_3192))))

def part4_3194 : Tree :=
  (ask 109 (leaf 3) (ask 67 (ask 12 (leaf 5) (leaf 3)) (ask 11 (leaf 5) (ask 60 (leaf 5) (leaf 7)))))

def part4_3195 : Tree :=
  (ask 193 (ask 10 (leaf 3) (ask 16 (leaf 3) (leaf 2))) (ask 67 (ask 12 (leaf 5) (leaf 3)) (ask 60 (leaf 5) (leaf 7))))

def part4_3196 : Tree :=
  (ask 207 (ask 2 (leaf 5) (ask 17 (leaf 5) (leaf 3))) (ask 88 (leaf 3) (ask 130 (ask 15 (leaf 5) (leaf 3)) (ask 32 (leaf 5) (leaf 7)))))

def part4_3197 : Tree :=
  (ask 74 (leaf 5) (leaf 7))

def part4_3198 : Tree :=
  (ask 60 (ask 95 (leaf 5) (ask 130 (leaf 5) (leaf 7))) (ask 88 (ask 193 (ask 3 (leaf 5) (leaf 3)) (leaf 7)) (ask 32 (ask 207 (leaf 5) (leaf 7)) (ask 39 part4_3197 part4_1344))))

def part4_3199 : Tree :=
  (ask 67 (leaf 5) (ask 5 (ask 19 (leaf 7) (leaf 5)) (leaf 5)))

def part4_3200 : Tree :=
  (ask 19 (ask 5 (leaf 7) (ask 110 (leaf 7) (ask 2 (leaf 5) (leaf 3)))) (ask 67 (leaf 5) (ask 5 (leaf 7) (ask 47 (leaf 5) (leaf 7)))))

def part4_3201 : Tree :=
  (ask 67 (ask 5 (leaf 7) (ask 110 (leaf 7) (ask 2 (leaf 5) (leaf 3)))) (leaf 7))

def part4_3202 : Tree :=
  (ask 5 (leaf 7) (ask 47 (leaf 5) (leaf 7)))

def part4_3203 : Tree :=
  (ask 39 (ask 74 (leaf 5) (leaf 7)) (leaf 7))

def part4_3204 : Tree :=
  (ask 67 (ask 32 (ask 27 (leaf 5) (ask 42 (leaf 5) (leaf 3))) (ask 130 (leaf 3) (ask 46 (leaf 3) part4_3202))) (ask 46 (ask 151 (ask 6 (leaf 5) (leaf 3)) (ask 18 (leaf 2) (leaf 7))) (ask 18 (ask 88 (leaf 5) (leaf 7)) (ask 32 part4_3202 part4_3203))))

def part4_3205 : Tree :=
  (ask 67 (leaf 3) (ask 88 (leaf 3) (ask 151 (ask 6 (leaf 5) (leaf 3)) (leaf 7))))

def part4_3206 : Tree :=
  (ask 60 (ask 95 (leaf 5) (leaf 7)) (leaf 7))

def part4_3207 : Tree :=
  (ask 151 (ask 67 (leaf 3) (ask 88 (leaf 3) (leaf 7))) (ask 67 (ask 207 (leaf 5) (ask 88 (leaf 3) (leaf 7))) (ask 18 (ask 88 (leaf 5) (leaf 7)) (ask 39 part4_3197 part4_3206))))

def part4_3208 : Tree :=
  (ask 90 (leaf 7) (ask 21 (leaf 5) (leaf 3)))

def part4_3209 : Tree :=
  (ask 67 (leaf 3) (leaf 7))

def part4_3210 : Tree :=
  (ask 88 (ask 3 (leaf 5) (leaf 3)) (leaf 7))

def part4_3211 : Tree :=
  (ask 11 (ask 46 (leaf 5) (leaf 7)) (ask 32 (ask 67 (leaf 5) (leaf 7)) (ask 39 (ask 74 (leaf 5) (leaf 7)) (leaf 7))))

def part4_3212 : Tree :=
  (ask 15 (ask 46 (ask 120 (leaf 7) (ask 57 (leaf 7) part4_211)) (leaf 7)) (ask 6 (ask 186 (ask 20 part4_68 (leaf 5)) (ask 46 part4_3208 (leaf 7))) (ask 130 (ask 46 (leaf 3) part4_3209) (ask 13 part4_3210 part4_3211))))

def part4_3213 : Tree :=
  (ask 27 (leaf 5) (leaf 3))

def part4_3214 : Tree :=
  (ask 109 (leaf 5) (leaf 7))

def part4_3215 : Tree :=
  (ask 67 (ask 27 (leaf 5) (leaf 3)) (leaf 7))

def part4_3216 : Tree :=
  (ask 74 (ask 109 (leaf 5) (leaf 7)) (leaf 7))

def part4_3217 : Tree :=
  (ask 67 (leaf 5) (ask 207 (leaf 5) (leaf 7)))

def part4_3218 : Tree :=
  (ask 67 (ask 207 (leaf 5) (leaf 7)) (leaf 7))

def part4_3219 : Tree :=
  (ask 18 (ask 88 (leaf 5) (leaf 7)) (ask 32 (ask 67 (leaf 5) (leaf 7)) (ask 39 (ask 74 (leaf 5) (leaf 7)) (leaf 7))))

def part4_3220 : Tree :=
  (ask 20 (leaf 7) (ask 30 (leaf 7) (ask 35 (leaf 7) (ask 11 part4_3174 part4_3219))))

def part4_3221 : Tree :=
  (ask 8 (ask 18 (ask 88 (leaf 5) (ask 123 (leaf 5) (leaf 7))) (ask 32 (ask 47 part4_3213 (leaf 7)) (ask 39 part4_3197 part4_2837))) (ask 19 (ask 39 (ask 74 (leaf 5) part4_3214) (ask 82 part4_3215 part4_3216)) (ask 22 (ask 32 part4_3217 part4_3218) (ask 10 (leaf 7) part4_3220))))

def part4_3222 : Tree :=
  (ask 25 (ask 46 (ask 88 (leaf 3) (ask 193 (leaf 3) part4_3194)) (ask 151 (ask 88 (leaf 3) part4_3195) (ask 67 part4_3196 part4_3198))) (ask 12 (ask 207 (ask 32 part4_3199 part4_3200) (ask 75 part4_3201 part4_3204)) (ask 40 (ask 46 part4_3205 part4_3207) (ask 1 part4_3212 part4_3221))))

def part4_3223 : Tree :=
  (ask 22 (ask 88 (leaf 3) (ask 148 (ask 15 (leaf 7) (leaf 3)) (ask 6 (leaf 5) (leaf 2)))) (ask 16 (ask 6 (leaf 5) (ask 36 (leaf 5) part4_2444)) (ask 6 (ask 26 (leaf 5) (leaf 2)) (leaf 2))))

def part4_3224 : Tree :=
  (ask 22 (leaf 3) (ask 52 (leaf 3) (ask 6 (leaf 5) (ask 10 (leaf 3) (leaf 2)))))

def part4_3225 : Tree :=
  (ask 22 (ask 64 (ask 36 (leaf 7) (ask 10 (leaf 3) (leaf 2))) (leaf 2)) (leaf 2))

def part4_3226 : Tree :=
  (ask 99 (ask 22 (ask 36 (leaf 7) (ask 78 (leaf 7) part4_2444)) (ask 8 (ask 36 (leaf 7) (leaf 2)) (leaf 2))) (ask 88 (leaf 3) (ask 130 (ask 15 (leaf 5) (leaf 3)) (ask 11 part4_1528 (leaf 7)))))

def part4_3227 : Tree :=
  (ask 11 (leaf 5) (ask 15 (ask 8 (leaf 7) (leaf 5)) (leaf 5)))

def part4_3228 : Tree :=
  (ask 43 (ask 50 (leaf 7) (ask 190 (ask 8 (leaf 7) (leaf 3)) (ask 6 (leaf 5) (leaf 2)))) (ask 11 (leaf 5) (ask 46 (leaf 5) (leaf 7))))

def part4_3229 : Tree :=
  (ask 120 (leaf 7) (ask 162 (leaf 7) (ask 11 (ask 6 (leaf 5) part4_1551) (ask 88 part4_220 (leaf 7)))))

def part4_3230 : Tree :=
  (ask 46 (ask 11 (ask 6 (leaf 5) (ask 36 (leaf 5) part4_2444)) (ask 88 (leaf 3) (ask 116 (leaf 5) part4_3209))) (ask 123 (ask 11 (leaf 2) (ask 39 (leaf 2) (leaf 7))) (ask 67 (ask 207 part4_3150 part4_2824) (ask 11 part4_2840 part4_3203))))

def part4_3231 : Tree :=
  (ask 50 (leaf 7) (ask 85 (leaf 7) (ask 11 (leaf 5) (ask 18 (leaf 5) (leaf 7)))))

def part4_3232 : Tree :=
  (ask 11 (ask 8 (leaf 7) (ask 148 (leaf 7) (ask 6 (leaf 5) (leaf 2)))) (leaf 7))

def part4_3233 : Tree :=
  (ask 186 (ask 11 (leaf 5) (ask 46 (leaf 5) (leaf 7))) (ask 11 (ask 116 (ask 6 (leaf 5) (leaf 3)) (leaf 7)) (ask 25 (ask 130 part4_508 (leaf 7)) (ask 32 part4_1399 part4_3203))))

def part4_3234 : Tree :=
  (ask 11 (leaf 2) (leaf 7))

def part4_3235 : Tree :=
  (ask 137 (ask 200 (ask 26 (leaf 3) (ask 30 (leaf 5) part4_1551)) (ask 26 (ask 12 (leaf 7) part4_1551) (leaf 2))) (ask 60 (ask 12 (ask 26 (leaf 7) (leaf 5)) (leaf 5)) (ask 12 (leaf 7) (ask 200 part4_508 part4_3234))))

def part4_3236 : Tree :=
  (ask 96 (leaf 7) (ask 25 (ask 130 (ask 15 (leaf 5) (leaf 3)) (ask 11 (leaf 2) (leaf 7))) (ask 32 (ask 137 part4_2431 (leaf 7)) (ask 18 part4_1343 part4_3203))))

def part4_3237 : Tree :=
  (ask 46 (leaf 3) (leaf 7))

def part4_3238 : Tree :=
  (ask 39 (ask 144 (leaf 5) (ask 179 (ask 14 (leaf 5) (leaf 2)) (ask 25 (leaf 3) (leaf 7)))) (ask 25 (ask 46 (leaf 3) (ask 67 (leaf 3) (leaf 7))) (ask 67 (ask 207 (leaf 5) part4_3237) (ask 18 part4_1343 part4_3216))))

def part4_3239 : Tree :=
  (ask 103 (ask 3 (leaf 5) (leaf 3)) (leaf 7))

def part4_3240 : Tree :=
  (ask 13 (ask 18 (ask 123 (leaf 5) (leaf 7)) (leaf 7)) (ask 20 (ask 25 (ask 60 (leaf 5) (leaf 7)) (leaf 7)) (ask 32 (ask 67 part4_2804 (leaf 7)) (ask 39 part4_3216 (leaf 7)))))

def part4_3241 : Tree :=
  (ask 47 (ask 207 (ask 32 (leaf 5) (ask 67 (leaf 5) (leaf 7))) (ask 68 (ask 158 part4_220 (leaf 7)) (ask 32 part4_1399 (leaf 7)))) (ask 88 (ask 18 (ask 123 (leaf 5) part4_3158) (ask 193 part4_3239 (leaf 7))) (ask 11 (ask 46 part4_2840 (leaf 7)) (ask 6 (leaf 7) part4_3240))))

def part4_3242 : Tree :=
  (ask 151 (ask 25 (ask 46 (ask 141 part4_3223 part4_3224) (ask 39 part4_3225 part4_3226)) (ask 186 (ask 116 part4_3227 part4_3228) (ask 8 part4_3229 part4_3230))) (ask 36 (ask 78 (ask 15 (leaf 7) part4_3231) (ask 183 part4_3232 part4_3233)) (ask 5 (ask 95 part4_3235 part4_3236) (ask 19 part4_3238 part4_3241))))

def part4_3243 : Tree :=
  (ask 117 (leaf 7) (ask 15 (leaf 5) (leaf 3)))

def part4_3244 : Tree :=
  (ask 33 (leaf 7) (leaf 3))

def part4_3245 : Tree :=
  (ask 155 (ask 25 (ask 60 (leaf 5) (ask 180 part4_237 part4_1551)) (ask 75 (ask 12 (leaf 7) part4_3243) (ask 12 part4_3244 (leaf 3)))) (ask 12 (leaf 7) (ask 117 (leaf 7) (ask 33 (leaf 7) part4_508))))

def part4_3246 : Tree :=
  (ask 11 (ask 12 (ask 19 (ask 33 (leaf 7) (leaf 3)) (leaf 3)) (leaf 3)) (ask 116 (ask 12 (ask 19 (leaf 7) (leaf 3)) (leaf 3)) (ask 200 (ask 61 (leaf 7) part4_401) (leaf 7))))

def part4_3247 : Tree :=
  (ask 130 (leaf 5) (ask 190 (leaf 5) (ask 200 (ask 10 (leaf 5) (leaf 3)) (ask 11 (leaf 2) (leaf 7)))))

def part4_3248 : Tree :=
  (ask 25 (ask 130 (leaf 5) (leaf 7)) (ask 32 (ask 67 (leaf 5) (leaf 7)) (leaf 7)))

def part4_3249 : Tree :=
  (ask 200 (ask 165 (ask 30 (leaf 5) (ask 90 (leaf 5) part4_1551)) (ask 11 (leaf 3) (ask 50 part4_508 (leaf 7)))) (ask 151 (ask 11 (leaf 2) (ask 25 (leaf 2) (leaf 7))) (ask 29 (ask 74 part4_387 part4_3234) (ask 18 part4_1343 part4_3248))))

def part4_3250 : Tree :=
  (ask 32 (ask 19 (leaf 7) (ask 54 (leaf 7) (ask 89 (leaf 7) (leaf 5)))) (leaf 7))

def part4_3251 : Tree :=
  (ask 117 (leaf 7) (ask 8 (ask 158 (ask 3 (leaf 5) (leaf 3)) (leaf 7)) (ask 11 (ask 46 (leaf 5) (leaf 7)) (ask 25 part4_3166 part4_3203))))

def part4_3252 : Tree :=
  (ask 74 (ask 39 (ask 9 (leaf 5) (ask 24 (leaf 5) (leaf 3))) (ask 11 (leaf 3) (ask 179 part4_387 (leaf 7)))) (ask 137 (ask 32 (ask 12 (leaf 5) (leaf 3)) (ask 11 (leaf 2) (leaf 7))) (ask 18 (ask 88 (leaf 5) (leaf 7)) (ask 25 part4_3166 part4_3167))))

def part4_3253 : Tree :=
  (ask 165 (leaf 5) (leaf 7))

def part4_3254 : Tree :=
  (ask 22 (ask 12 (leaf 5) (leaf 3)) (leaf 7))

def part4_3255 : Tree :=
  (ask 130 (ask 165 (leaf 5) (leaf 7)) (leaf 7))

def part4_3256 : Tree :=
  (ask 137 (leaf 5) (ask 207 (leaf 5) (leaf 7)))

def part4_3257 : Tree :=
  (ask 137 (ask 207 (leaf 5) (leaf 7)) (leaf 7))

def part4_3258 : Tree :=
  (ask 13 (ask 18 (ask 88 (leaf 5) (leaf 7)) (leaf 7)) (ask 20 (ask 60 (ask 130 (leaf 5) (leaf 7)) (leaf 7)) (ask 39 (ask 74 part4_3214 (leaf 7)) (ask 67 part4_3257 (leaf 7)))))

def part4_3259 : Tree :=
  (ask 8 (ask 18 (ask 88 (leaf 5) (ask 123 (leaf 5) (leaf 7))) (ask 50 (ask 200 part4_508 (leaf 7)) (ask 32 part4_1399 part4_2837))) (ask 25 (ask 60 (ask 130 (leaf 5) part4_3253) (ask 67 part4_3254 part4_3255)) (ask 32 (ask 67 part4_3256 part4_3257) (ask 6 (leaf 7) part4_3258))))

def part4_3260 : Tree :=
  (ask 74 (leaf 5) (ask 109 (leaf 5) (ask 179 (leaf 5) (leaf 7))))

def part4_3261 : Tree :=
  (ask 179 (leaf 5) (leaf 7))

def part4_3262 : Tree :=
  (ask 74 (ask 109 (leaf 5) (ask 179 (leaf 5) (leaf 7))) (ask 22 (ask 67 (ask 2 (leaf 5) (leaf 3)) (leaf 7)) (ask 18 (ask 88 (leaf 5) (leaf 7)) (ask 109 part4_3261 (leaf 7)))))

def part4_3263 : Tree :=
  (ask 88 (ask 18 (ask 3 (leaf 5) (ask 33 (leaf 5) (leaf 3))) (ask 25 (leaf 3) (ask 193 part4_220 (leaf 7)))) (ask 67 (ask 207 (ask 2 (leaf 5) (leaf 2)) (ask 25 (leaf 3) (leaf 7))) (ask 18 (ask 123 (leaf 5) (leaf 7)) (ask 39 part4_3197 (leaf 7)))))

def part4_3264 : Tree :=
  (ask 29 (ask 9 (leaf 5) (leaf 3)) (leaf 7))

def part4_3265 : Tree :=
  (ask 109 (ask 179 (leaf 5) (leaf 7)) (leaf 7))

def part4_3266 : Tree :=
  (ask 13 (ask 18 (ask 88 (leaf 5) (leaf 7)) (leaf 7)) (ask 20 (ask 25 (ask 60 (leaf 5) (leaf 7)) (leaf 7)) (ask 32 (ask 67 part4_2804 (leaf 7)) (ask 39 part4_3265 (leaf 7)))))

def part4_3267 : Tree :=
  (ask 22 (ask 207 (ask 32 (leaf 5) (ask 67 (leaf 5) (leaf 7))) (ask 64 (ask 109 part4_387 (leaf 7)) (ask 32 part4_1399 (leaf 7)))) (ask 74 (ask 39 (ask 109 (leaf 5) part4_3261) (ask 179 part4_3264 (leaf 7))) (ask 11 (ask 46 part4_2840 (leaf 7)) (ask 6 (leaf 7) part4_3266))))

def part4_3268 : Tree :=
  (ask 88 (ask 123 (leaf 5) (ask 158 (leaf 5) (ask 193 (leaf 5) (leaf 7)))) (ask 193 (ask 123 (leaf 5) (ask 158 (leaf 5) (leaf 7))) (ask 32 (ask 137 part4_1443 (leaf 7)) (ask 123 part4_3158 (leaf 7)))))

def part4_3269 : Tree :=
  (ask 137 (ask 12 (leaf 5) (leaf 3)) (leaf 7))

def part4_3270 : Tree :=
  (ask 193 (leaf 5) (leaf 7))

def part4_3271 : Tree :=
  (ask 173 (ask 3 (leaf 5) (leaf 3)) (leaf 7))

def part4_3272 : Tree :=
  (ask 13 (ask 88 (ask 123 (leaf 5) (leaf 7)) (leaf 7)) (ask 20 (ask 25 (ask 60 (leaf 5) (leaf 7)) (leaf 7)) (ask 32 (ask 67 part4_2804 (leaf 7)) (ask 39 part4_3216 (leaf 7)))))

def part4_3273 : Tree :=
  (ask 47 (ask 68 (ask 11 (leaf 3) (ask 32 part4_2431 part4_1343)) (ask 207 (ask 32 (leaf 5) part4_1399) (ask 32 part4_3269 (leaf 7)))) (ask 158 (ask 123 (ask 88 (leaf 5) part4_3270) (ask 68 part4_3271 (leaf 7))) (ask 11 (ask 46 part4_2840 (leaf 7)) (ask 6 (leaf 7) part4_3272))))

def part4_3274 : Tree :=
  (ask 22 (leaf 5) (leaf 7))

def part4_3275 : Tree :=
  (ask 57 (ask 2 (leaf 5) (leaf 3)) (leaf 7))

def part4_3276 : Tree :=
  (ask 11 (leaf 5) (leaf 7))

def part4_3277 : Tree :=
  (ask 18 (ask 88 (leaf 5) (leaf 7)) (ask 39 (ask 74 (leaf 5) (leaf 7)) (ask 67 (ask 137 (leaf 5) (leaf 7)) (leaf 7))))

def part4_3278 : Tree :=
  (ask 20 (leaf 7) (ask 30 (leaf 7) (ask 35 (leaf 7) (ask 26 part4_3276 part4_3277))))

def part4_3279 : Tree :=
  (ask 32 (ask 67 (ask 137 (leaf 5) (ask 207 (leaf 5) part4_3274)) (ask 137 (ask 207 (leaf 5) part4_3274) (ask 207 part4_3274 (leaf 7)))) (ask 117 (ask 137 (ask 67 (leaf 5) part4_2966) (ask 207 part4_3275 (leaf 7))) (ask 15 (ask 25 part4_3166 (leaf 7)) (ask 10 (leaf 7) part4_3278))))

def part4_3280 : Tree :=
  (ask 82 (ask 27 (leaf 5) (leaf 3)) (leaf 7))

def part4_3281 : Tree :=
  (ask 11 (leaf 5) (ask 116 (leaf 5) (leaf 7)))

def part4_3282 : Tree :=
  (ask 11 (ask 116 (ask 16 (leaf 5) (leaf 3)) (leaf 7)) (leaf 7))

def part4_3283 : Tree :=
  (ask 18 (ask 88 (leaf 5) (leaf 7)) (ask 25 (ask 60 (leaf 5) (leaf 7)) (ask 39 (ask 74 (leaf 5) (leaf 7)) (leaf 7))))

def part4_3284 : Tree :=
  (ask 17 (leaf 7) (ask 27 (leaf 7) (ask 42 (leaf 7) (ask 11 part4_3174 part4_3283))))

def part4_3285 : Tree :=
  (ask 25 (ask 40 (leaf 5) (ask 75 (leaf 5) (leaf 7))) (ask 60 (ask 95 (leaf 5) (leaf 7)) (leaf 7)))

def part4_3286 : Tree :=
  (ask 18 (ask 33 (ask 88 (leaf 5) (leaf 7)) (leaf 7)) (ask 25 (ask 60 (ask 40 (leaf 5) (leaf 7)) (leaf 7)) (ask 39 (ask 74 part4_3214 (leaf 7)) (leaf 7))))

def part4_3287 : Tree :=
  (ask 43 (leaf 5) (leaf 7))

def part4_3288 : Tree :=
  (ask 33 (ask 43 (ask 88 (leaf 5) (ask 123 (leaf 5) (leaf 7))) (ask 78 (ask 88 (leaf 5) (leaf 7)) (leaf 7))) (ask 54 (ask 29 (ask 39 (leaf 5) (leaf 7)) (leaf 7)) (ask 68 (ask 103 part4_3287 (leaf 7)) (leaf 7))))

def part4_3289 : Tree :=
  (ask 29 (leaf 5) (leaf 7))

def part4_3290 : Tree :=
  (ask 36 (leaf 5) (leaf 7))

def part4_3291 : Tree :=
  (ask 21 (leaf 7) (ask 56 (leaf 7) (leaf 5)))

def part4_3292 : Tree :=
  (ask 67 (ask 137 (leaf 5) (leaf 7)) (leaf 7))

def part4_3293 : Tree :=
  (ask 3 (ask 88 (ask 123 (ask 158 part4_896 (leaf 7)) (leaf 7)) (leaf 7)) (ask 14 (ask 74 (ask 109 part4_3291 (leaf 7)) (leaf 7)) (ask 25 (ask 60 part4_1861 (leaf 7)) (ask 32 part4_3292 (leaf 7)))))

def part4_3294 : Tree :=
  (ask 39 (ask 74 (ask 29 (ask 54 (leaf 5) part4_1913) (ask 64 part4_1915 (leaf 7))) (ask 109 (ask 144 part4_3289 (leaf 7)) (leaf 7))) (ask 11 (ask 46 (ask 116 part4_3290 (leaf 7)) (leaf 7)) (ask 6 (leaf 7) (ask 16 (leaf 7) part4_3293))))

def part4_3295 : Tree :=
  (ask 22 (ask 127 (ask 207 (ask 32 (leaf 5) part4_1399) (ask 67 part4_3280 (leaf 7))) (ask 15 (ask 25 part4_3166 (leaf 7)) (ask 10 (leaf 7) part4_3220))) (ask 26 (ask 131 (ask 46 part4_3281 part4_3282) (ask 2 (leaf 7) part4_3284)) (ask 15 (ask 50 part4_3285 part4_3286) (ask 18 part4_3288 part4_3294))))

def part4_3296 : Tree :=
  (ask 5 (ask 95 (ask 26 (ask 145 part4_3245 part4_3246) (ask 60 part4_3247 part4_3249)) (ask 96 (ask 12 part4_3250 part4_3251) (ask 29 part4_3252 part4_3259))) (ask 19 (ask 144 (ask 39 part4_3260 part4_3262) (ask 43 part4_3263 part4_3267)) (ask 8 (ask 18 part4_3268 part4_3273) (ask 12 part4_3279 part4_3295))))

def part4_3297 : Tree :=
  (ask 81 (ask 25 (ask 16 (ask 156 part4_3029 part4_3039) (ask 9 part4_3046 part4_3056)) (ask 116 (ask 151 part4_3066 part4_3078) (ask 39 part4_3089 part4_3112))) (ask 53 (ask 123 (ask 28 part4_3124 part4_3139) (ask 74 part4_3149 part4_3180)) (ask 172 (ask 137 part4_3193 part4_3222) (ask 1 part4_3242 part4_3296))))

def part4_3298 : Tree :=
  (ask 11 (ask 18 (ask 25 (ask 32 (leaf 7) part4_494) (ask 60 (leaf 7) part4_495)) (ask 43 (leaf 7) (ask 53 (leaf 7) (leaf 5)))) (ask 36 (leaf 7) (ask 71 (leaf 7) (leaf 5))))

def part4_3299 : Tree :=
  (ask 15 (ask 8 (ask 22 (ask 4 part4_3298 (leaf 7)) (ask 57 part4_1047 part4_1048)) (ask 23 (ask 22 part4_41 part4_128) (ask 43 part4_203 (leaf 5)))) (ask 100 (ask 72 (ask 23 part4_2846 part4_4) (ask 177 (leaf 7) part4_220)) (ask 135 (ask 170 (leaf 7) (leaf 5)) (leaf 5))))

def part4_3300 : Tree :=
  (ask 99 (ask 51 (ask 58 (ask 72 part4_2849 part4_30) (ask 163 (leaf 7) part4_401)) (ask 86 (ask 121 (leaf 7) (leaf 5)) (leaf 5))) (ask 51 (leaf 7) (ask 86 (leaf 7) (ask 121 (leaf 7) (leaf 5)))))

def part4_3301 : Tree :=
  (ask 135 (ask 23 (ask 51 (ask 72 part4_2851 part4_30) (ask 86 (leaf 7) (leaf 5))) (ask 128 (leaf 7) (ask 5 (leaf 5) (leaf 3)))) (ask 170 (ask 205 (leaf 7) (leaf 5)) (leaf 5)))

def part4_3302 : Tree :=
  (ask 170 (ask 51 (ask 23 (ask 65 part4_2390 part4_63) (ask 128 (leaf 7) (leaf 5))) (ask 135 (ask 86 (leaf 7) (leaf 5)) (ask 1 (leaf 3) (leaf 2)))) (ask 65 (ask 100 (leaf 7) (leaf 5)) (leaf 5)))

def part4_3303 : Tree :=
  (ask 23 (ask 51 (ask 135 (ask 128 (leaf 7) (leaf 5)) (ask 12 (leaf 5) (leaf 3))) (leaf 3)) (ask 24 (leaf 5) (ask 6 (leaf 5) (leaf 3))))

def part4_3304 : Tree :=
  (ask 23 (ask 135 (ask 128 (leaf 7) (leaf 5)) (ask 6 (leaf 5) (leaf 3))) (leaf 5))

def part4_3305 : Tree :=
  (ask 86 (leaf 7) (ask 121 (leaf 7) (leaf 5)))

def part4_3306 : Tree :=
  (ask 51 (ask 23 (ask 65 (ask 72 part4_3305 part4_30) (ask 135 (leaf 7) (leaf 5))) (ask 93 (leaf 7) (leaf 5))) (ask 86 (ask 121 (leaf 7) (leaf 5)) (leaf 5)))

def part4_3307 : Tree :=
  (ask 142 (ask 100 (ask 51 (ask 93 (leaf 7) (leaf 5)) (leaf 5)) (ask 22 (leaf 5) (leaf 3))) (leaf 3))

def part4_3308 : Tree :=
  (ask 4 (leaf 5) (ask 22 (leaf 5) (leaf 3)))

def part4_3309 : Tree :=
  (ask 51 (ask 58 (ask 65 (leaf 7) (leaf 5)) (ask 1 (leaf 5) (leaf 3))) (ask 12 (leaf 5) (leaf 3)))

def part4_3310 : Tree :=
  (ask 4 (leaf 5) (ask 12 (leaf 5) (leaf 2)))

def part4_3311 : Tree :=
  (ask 16 (ask 93 (ask 65 (ask 1 part4_3299 part4_3300) (ask 100 part4_3301 part4_2853)) (ask 58 (ask 198 part4_3302 part4_3303) (ask 163 part4_3304 (leaf 5)))) (ask 156 (ask 58 (ask 100 part4_3306 part4_2866) (ask 23 part4_3307 part4_3308)) (ask 191 (ask 86 part4_3309 part4_3310) (leaf 5))))

def part4_3312 : Tree :=
  (ask 142 (leaf 7) (ask 177 (leaf 7) (leaf 5)))

def part4_3313 : Tree :=
  (ask 107 (ask 16 (ask 58 (ask 65 part4_3312 part4_600) (ask 93 (leaf 7) (leaf 5))) (ask 51 (leaf 7) (leaf 5))) (ask 142 (ask 177 (leaf 7) (leaf 5)) (leaf 5)))

def part4_3314 : Tree :=
  (ask 65 (ask 142 (ask 135 (leaf 7) (leaf 5)) (ask 1 (leaf 5) (leaf 3))) (leaf 5))

def part4_3315 : Tree :=
  (ask 65 (ask 93 (ask 107 (leaf 7) (leaf 5)) (leaf 5)) (ask 11 (leaf 5) (leaf 3)))

def part4_3316 : Tree :=
  (ask 23 (ask 51 (ask 65 (ask 107 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5)) (ask 29 (leaf 5) (leaf 3)))

def part4_3317 : Tree :=
  (ask 74 (leaf 5) (ask 6 (leaf 3) (leaf 2)))

def part4_3318 : Tree :=
  (ask 16 (ask 23 (ask 65 (ask 142 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5)) (ask 4 (leaf 5) (leaf 2)))

def part4_3319 : Tree :=
  (ask 54 (leaf 5) (ask 4 (leaf 3) (leaf 2)))

def part4_3320 : Tree :=
  (ask 104 (leaf 5) (ask 4 (leaf 3) (leaf 2)))

def part4_3321 : Tree :=
  (ask 72 (ask 86 (ask 23 (ask 100 part4_3313 part4_3314) (ask 58 part4_3315 (leaf 5))) (ask 16 (ask 44 part4_3316 (leaf 3)) (ask 44 (leaf 5) part4_3317))) (ask 107 (ask 177 (ask 44 part4_3318 (leaf 2)) (ask 24 (leaf 5) part4_3319)) (ask 44 (leaf 5) (ask 74 (leaf 5) part4_3320))))

def part4_3322 : Tree :=
  (ask 65 (ask 2 (ask 16 (ask 23 part4_130 part4_52) (ask 51 (leaf 7) (leaf 5))) (ask 177 (leaf 7) (leaf 5))) (ask 100 (ask 135 (leaf 7) (leaf 5)) (leaf 5)))

def part4_3323 : Tree :=
  (ask 2 (ask 135 (ask 177 (leaf 7) (leaf 5)) (ask 3 (leaf 5) (leaf 3))) (leaf 5))

def part4_3324 : Tree :=
  (ask 100 (ask 2 (ask 23 (leaf 7) (leaf 5)) (leaf 5)) (ask 1 (leaf 5) (leaf 3)))

def part4_3325 : Tree :=
  (ask 16 (ask 2 (ask 23 (ask 65 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5)) (ask 4 (leaf 5) (leaf 3)))

def part4_3326 : Tree :=
  (ask 79 (leaf 5) (ask 5 (leaf 3) (leaf 2)))

def part4_3327 : Tree :=
  (ask 16 (ask 2 (ask 65 (leaf 7) (leaf 5)) (leaf 5)) (ask 13 (leaf 5) (leaf 3)))

def part4_3328 : Tree :=
  (ask 29 (leaf 5) (ask 3 (leaf 3) (leaf 2)))

def part4_3329 : Tree :=
  (ask 29 (leaf 5) (ask 39 (leaf 5) (leaf 2)))

def part4_3330 : Tree :=
  (ask 29 (ask 39 (leaf 5) (leaf 2)) (leaf 2))

def part4_3331 : Tree :=
  (ask 39 (leaf 5) (leaf 2))

def part4_3332 : Tree :=
  (ask 107 (ask 121 (ask 58 (ask 72 part4_3322 part4_3323) (ask 93 part4_3324 (leaf 5))) (ask 51 (ask 79 part4_3325 (leaf 3)) (ask 19 (leaf 5) part4_3326))) (ask 72 (ask 177 (ask 23 part4_3327 part4_3328) (ask 19 part4_3329 part4_3330)) (ask 19 (leaf 5) (ask 29 (leaf 5) part4_3331))))

def part4_3333 : Tree :=
  (ask 109 (ask 25 (ask 11 (ask 18 part4_659 (leaf 5)) (leaf 5)) (ask 19 (leaf 5) (leaf 3))) (leaf 3))

def part4_3334 : Tree :=
  (ask 19 (leaf 5) (ask 34 (leaf 5) (leaf 3)))

def part4_3335 : Tree :=
  (ask 79 (leaf 5) (ask 109 (leaf 5) (ask 3 (leaf 3) (leaf 2))))

def part4_3336 : Tree :=
  (ask 64 (leaf 5) (ask 79 (leaf 5) (leaf 3)))

def part4_3337 : Tree :=
  (ask 34 (ask 64 (leaf 5) (leaf 3)) (leaf 3))

def part4_3338 : Tree :=
  (ask 34 (leaf 5) (ask 64 (leaf 5) (ask 6 (leaf 3) (leaf 2))))

def part4_3339 : Tree :=
  (ask 64 (ask 79 (leaf 5) (leaf 3)) (leaf 3))

def part4_3340 : Tree :=
  (ask 34 (leaf 5) (ask 64 (leaf 5) (leaf 3)))

def part4_3341 : Tree :=
  (ask 19 (ask 34 (leaf 5) (ask 64 (leaf 5) (leaf 3))) (ask 34 (ask 64 (leaf 5) (leaf 3)) (leaf 3)))

def part4_3342 : Tree :=
  (ask 102 (leaf 3) (ask 18 (ask 13 (leaf 5) (leaf 3)) (ask 11 (leaf 5) (ask 25 (leaf 5) part4_2836))))

def part4_3343 : Tree :=
  (ask 4 (ask 32 (ask 137 (ask 102 part4_3333 part4_3334) (ask 19 (leaf 5) part4_3335)) (ask 19 (leaf 5) (ask 34 (leaf 5) part4_3336))) (ask 137 (ask 19 (ask 2 part4_3337 part4_3338) (ask 34 part4_3339 (leaf 3))) (ask 109 (ask 19 (leaf 5) part4_3340) (ask 74 part4_3341 part4_3342))))

def part4_3344 : Tree :=
  (ask 115 (leaf 7) (ask 150 (leaf 7) (leaf 5)))

def part4_3345 : Tree :=
  (ask 87 (ask 31 (ask 38 (ask 52 part4_3344 part4_790) (ask 73 (leaf 7) (leaf 5))) (ask 136 (leaf 7) (ask 13 (leaf 5) (leaf 3)))) (ask 52 (ask 122 (leaf 7) (leaf 5)) (leaf 5)))

def part4_3346 : Tree :=
  (ask 73 (ask 87 (ask 38 (leaf 7) (leaf 5)) (ask 6 (leaf 5) (leaf 3))) (leaf 5))

def part4_3347 : Tree :=
  (ask 150 (ask 3 (ask 31 (ask 52 (leaf 7) (leaf 5)) (leaf 5)) (ask 15 (leaf 5) (leaf 3))) (leaf 3))

def part4_3348 : Tree :=
  (ask 24 (leaf 5) (ask 60 (leaf 5) (ask 2 (leaf 3) (leaf 2))))

def part4_3349 : Tree :=
  (ask 52 (ask 66 (ask 150 (leaf 7) (leaf 5)) (ask 3 (leaf 5) (leaf 3))) (ask 28 (leaf 5) (ask 2 (leaf 3) (leaf 2))))

def part4_3350 : Tree :=
  (ask 4 (ask 24 (leaf 5) (leaf 2)) (leaf 2))

def part4_3351 : Tree :=
  (ask 4 (leaf 5) (ask 34 (leaf 5) (ask 2 (leaf 3) (leaf 2))))

def part4_3352 : Tree :=
  (ask 66 (ask 3 (ask 52 (ask 150 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5)) (ask 24 (leaf 5) (ask 2 (leaf 3) (leaf 2))))

def part4_3353 : Tree :=
  (ask 4 (ask 24 (leaf 5) (ask 34 (leaf 5) (leaf 2))) (ask 24 (ask 34 (leaf 5) (leaf 2)) (leaf 2)))

def part4_3354 : Tree :=
  (ask 34 (leaf 5) (ask 64 (leaf 5) (ask 2 (leaf 3) (leaf 2))))

def part4_3355 : Tree :=
  (ask 80 (ask 10 (ask 66 (ask 3 part4_3345 part4_3346) (ask 136 part4_3347 part4_3348)) (ask 115 (ask 38 part4_3349 part4_3350) (ask 20 part4_1778 part4_3351))) (ask 164 (ask 115 (ask 10 part4_3352 part4_3353) (ask 4 (leaf 5) part4_3354)) (ask 4 (ask 24 part4_2735 part4_2736) (ask 24 part4_2736 (leaf 2)))))

def part4_3356 : Tree :=
  (ask 129 (ask 3 (ask 31 (ask 52 part4_323 (leaf 5)) (leaf 5)) (ask 39 (leaf 5) (leaf 3))) (leaf 3))

def part4_3357 : Tree :=
  (ask 5 (ask 20 (leaf 3) (ask 4 (leaf 5) (leaf 3))) (ask 4 (leaf 5) (ask 19 (leaf 5) (leaf 3))))

def part4_3358 : Tree :=
  (ask 84 (leaf 5) (ask 114 (leaf 5) (ask 2 (leaf 3) (leaf 2))))

def part4_3359 : Tree :=
  (ask 69 (leaf 5) (ask 84 (leaf 5) (leaf 3)))

def part4_3360 : Tree :=
  (ask 54 (ask 69 (leaf 5) (leaf 3)) (leaf 3))

def part4_3361 : Tree :=
  (ask 39 (ask 54 (leaf 5) (leaf 3)) (leaf 3))

def part4_3362 : Tree :=
  (ask 54 (leaf 5) (ask 84 (leaf 5) (ask 2 (leaf 3) (leaf 2))))

def part4_3363 : Tree :=
  (ask 4 (leaf 5) (ask 34 (leaf 5) (ask 44 (leaf 5) (leaf 2))))

def part4_3364 : Tree :=
  (ask 44 (ask 84 (leaf 5) (ask 114 (leaf 5) (ask 2 (leaf 3) (leaf 2)))) (ask 4 (ask 34 (leaf 5) (leaf 2)) (leaf 2)))

def part4_3365 : Tree :=
  (ask 39 (ask 54 (leaf 5) (ask 69 (leaf 5) (leaf 3))) (ask 54 (ask 69 (leaf 5) (leaf 3)) (leaf 3)))

def part4_3366 : Tree :=
  (ask 38 (ask 3 (ask 18 (leaf 5) (leaf 3)) (leaf 3)) (ask 59 (ask 54 (leaf 5) (ask 2 (leaf 3) (leaf 2))) (ask 31 (leaf 5) (ask 52 (leaf 5) (leaf 7)))))

def part4_3367 : Tree :=
  (ask 24 (ask 185 (ask 80 (ask 10 part4_3356 part4_3357) (ask 54 (leaf 5) part4_3358)) (ask 39 (leaf 5) (ask 54 (leaf 5) part4_3359))) (ask 80 (ask 20 (ask 39 part4_3360 (leaf 3)) (ask 50 part4_3361 part4_3362)) (ask 129 (ask 54 part4_3363 part4_3364) (ask 94 part4_3365 part4_3366))))

def part4_3368 : Tree :=
  (ask 51 (ask 23 (ask 72 (ask 100 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5)) (ask 39 (leaf 5) (leaf 3)))

def part4_3369 : Tree :=
  (ask 4 (leaf 5) (ask 19 (leaf 5) (leaf 3)))

def part4_3370 : Tree :=
  (ask 34 (leaf 5) (ask 54 (leaf 5) (ask 64 (leaf 5) (leaf 2))))

def part4_3371 : Tree :=
  (ask 29 (leaf 5) (ask 59 (leaf 5) (ask 74 (leaf 5) (leaf 3))))

def part4_3372 : Tree :=
  (ask 184 (leaf 5) (ask 51 (ask 11 (leaf 5) (leaf 3)) (ask 23 (leaf 5) (ask 114 (leaf 5) (leaf 7)))))

def part4_3373 : Tree :=
  (ask 2 (ask 170 (ask 65 (ask 37 part4_3368 part4_3369) (ask 19 (leaf 5) part4_3329)) (leaf 5)) (ask 44 (leaf 5) (ask 149 (ask 4 (leaf 5) part4_3370) (ask 79 part4_3371 part4_3372))))

def part4_3374 : Tree :=
  (ask 114 (leaf 5) (ask 144 (leaf 5) (ask 4 (leaf 3) (leaf 2))))

def part4_3375 : Tree :=
  (ask 4 (ask 34 (leaf 5) (ask 44 (leaf 5) (leaf 2))) (ask 34 (ask 44 (leaf 5) (leaf 2)) (leaf 2)))

def part4_3376 : Tree :=
  (ask 3 (ask 8 (leaf 5) (leaf 2)) (ask 31 (leaf 5) (ask 199 (leaf 5) (leaf 7))))

def part4_3377 : Tree :=
  (ask 54 (leaf 5) (ask 69 (leaf 5) (ask 84 (leaf 5) (leaf 3))))

def part4_3378 : Tree :=
  (ask 54 (ask 69 (leaf 5) (ask 84 (leaf 5) (leaf 3))) (ask 69 (ask 84 (leaf 5) (leaf 3)) (leaf 3)))

def part4_3379 : Tree :=
  (ask 10 (leaf 3) (ask 31 (ask 6 (leaf 5) (leaf 3)) (ask 3 (leaf 5) (ask 199 (leaf 5) (leaf 7)))))

def part4_3380 : Tree :=
  (ask 80 (leaf 3) (ask 38 (ask 3 (leaf 5) (leaf 3)) (ask 31 (leaf 5) (ask 164 (leaf 5) (leaf 7)))))

def part4_3381 : Tree :=
  (ask 66 (leaf 5) (ask 73 (ask 3 (leaf 5) (leaf 3)) (ask 101 (leaf 5) (leaf 7))))

def part4_3382 : Tree :=
  (ask 3 (ask 38 (leaf 5) (ask 73 (leaf 5) (leaf 7))) (ask 38 (ask 143 (ask 18 (leaf 5) (leaf 3)) (leaf 7)) (ask 66 (ask 101 (leaf 5) (leaf 7)) (ask 164 part4_2249 (leaf 7)))))

def part4_3383 : Tree :=
  (ask 129 (ask 94 (ask 54 (leaf 5) (ask 84 (leaf 5) part4_3374)) (ask 164 (ask 4 (leaf 5) part4_3354) (ask 59 part4_3375 part4_3376))) (ask 94 (ask 59 (ask 39 part4_3377 part4_3378) (ask 164 part4_2792 part4_3379)) (ask 59 (ask 199 part4_3362 part4_3380) (ask 31 part4_3381 part4_3382))))

def part4_3384 : Tree :=
  (ask 60 (ask 32 (ask 46 (ask 53 part4_2937 part4_452) (ask 81 (leaf 7) (leaf 5))) (ask 137 (leaf 7) (leaf 5))) (ask 95 (ask 130 (leaf 7) (leaf 5)) (leaf 5)))

def part4_3385 : Tree :=
  (ask 32 (ask 130 (ask 137 (leaf 7) (leaf 5)) (ask 1 (leaf 5) (leaf 3))) (leaf 5))

def part4_3386 : Tree :=
  (ask 60 (ask 32 (ask 53 (leaf 7) (leaf 5)) (leaf 5)) (ask 6 (leaf 5) (leaf 3)))

def part4_3387 : Tree :=
  (ask 18 (ask 46 (ask 60 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5))

def part4_3388 : Tree :=
  (ask 18 (ask 11 (ask 60 (ask 137 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5)) (ask 24 (leaf 5) (leaf 3)))

def part4_3389 : Tree :=
  (ask 69 (leaf 5) (leaf 3))

def part4_3390 : Tree :=
  (ask 102 (ask 11 (ask 18 (ask 67 part4_3384 part4_3385) (ask 88 part4_3386 (leaf 5))) (ask 81 (ask 32 part4_3387 part4_1088) (ask 19 (leaf 5) part4_2796))) (ask 67 (ask 32 (ask 144 part4_3388 (leaf 3)) (ask 24 (leaf 5) part4_3319)) (ask 24 (leaf 5) (ask 54 (leaf 5) part4_3389))))

def part4_3391 : Tree :=
  (ask 37 (ask 30 (ask 23 (leaf 7) (leaf 5)) (ask 6 (leaf 5) (leaf 3))) (ask 1 (leaf 5) (ask 5 (leaf 3) (leaf 2))))

def part4_3392 : Tree :=
  (ask 19 (leaf 5) (ask 79 (leaf 5) (ask 5 (leaf 3) (leaf 2))))

def part4_3393 : Tree :=
  (ask 19 (ask 59 (leaf 5) (leaf 2)) (leaf 2))

def part4_3394 : Tree :=
  (ask 109 (leaf 5) (ask 5 (leaf 3) (leaf 2)))

def part4_3395 : Tree :=
  (ask 29 (leaf 5) (ask 59 (leaf 5) (leaf 2)))

def part4_3396 : Tree :=
  (ask 51 (ask 1 (leaf 5) (leaf 3)) (ask 23 (leaf 5) (ask 149 (leaf 5) (leaf 7))))

def part4_3397 : Tree :=
  (ask 2 (ask 170 (ask 65 (ask 16 part4_3391 part4_1778) (ask 29 part4_3392 part4_3393)) (ask 19 (leaf 5) (ask 79 (leaf 5) part4_3394))) (ask 79 (leaf 5) (ask 184 (ask 19 (leaf 5) part4_3395) (ask 44 part4_3369 part4_3396))))

def part4_3398 : Tree :=
  (ask 15 (ask 22 (ask 8 (leaf 7) (leaf 5)) (ask 1 (leaf 5) (leaf 3))) (ask 21 (leaf 5) (ask 5 (leaf 3) (leaf 2))))

def part4_3399 : Tree :=
  (ask 24 (ask 54 (leaf 5) (leaf 3)) (leaf 3))

def part4_3400 : Tree :=
  (ask 69 (leaf 5) (ask 99 (leaf 5) (ask 5 (leaf 3) (leaf 2))))

def part4_3401 : Tree :=
  (ask 19 (ask 69 (leaf 5) (leaf 2)) (leaf 2))

def part4_3402 : Tree :=
  (ask 129 (leaf 5) (ask 5 (leaf 3) (leaf 2)))

def part4_3403 : Tree :=
  (ask 69 (leaf 5) (leaf 2))

def part4_3404 : Tree :=
  (ask 99 (leaf 5) (ask 1 (leaf 3) (leaf 2)))

def part4_3405 : Tree :=
  (ask 8 (ask 3 (leaf 5) (ask 5 (leaf 3) (leaf 2))) (ask 1 (leaf 5) (ask 64 (leaf 5) (leaf 7))))

def part4_3406 : Tree :=
  (ask 29 (ask 50 (ask 197 (ask 36 part4_3398 part4_3399) (ask 59 part4_3400 part4_3401)) (ask 69 (leaf 5) (ask 99 (leaf 5) part4_3402))) (ask 120 (ask 19 (ask 59 part4_3403 (leaf 2)) (leaf 2)) (ask 169 (ask 69 (leaf 5) part4_3404) (ask 162 (leaf 2) part4_3405))))

def part4_3407 : Tree :=
  (ask 11 (leaf 3) (ask 17 (leaf 3) (leaf 2)))

def part4_3408 : Tree :=
  (ask 69 (leaf 5) (ask 1 (leaf 3) (leaf 2)))

def part4_3409 : Tree :=
  (ask 11 (ask 6 (leaf 5) (leaf 3)) (ask 18 (leaf 5) (ask 67 (leaf 5) (leaf 7))))

def part4_3410 : Tree :=
  (ask 54 (leaf 5) (ask 69 (leaf 5) (leaf 3)))

def part4_3411 : Tree :=
  (ask 46 (ask 21 (leaf 5) (ask 1 (leaf 3) (leaf 2))) (ask 18 (leaf 5) (ask 74 (leaf 5) (leaf 7))))

def part4_3412 : Tree :=
  (ask 137 (leaf 3) (ask 53 (ask 3 (leaf 5) (leaf 3)) (ask 81 (leaf 5) (leaf 7))))

def part4_3413 : Tree :=
  (ask 53 (leaf 5) (ask 88 (leaf 5) (leaf 7)))

def part4_3414 : Tree :=
  (ask 25 (ask 130 (ask 15 (leaf 5) (leaf 3)) (leaf 7)) (ask 53 (ask 158 (ask 3 (leaf 5) (leaf 3)) (leaf 7)) (ask 46 (ask 81 (leaf 5) (leaf 7)) (ask 74 part4_3214 (leaf 7)))))

def part4_3415 : Tree :=
  (ask 32 (ask 95 (ask 5 (leaf 3) (ask 11 (leaf 3) part4_2232)) (ask 200 (ask 5 part4_3407 part4_889) (ask 4 part4_3408 part4_3409))) (ask 4 (ask 179 (ask 24 part4_3410 part4_3360) (ask 67 (leaf 3) part4_3411)) (ask 11 (ask 46 part4_3073 part4_3412) (ask 18 part4_3413 part4_3414))))

def part4_3416 : Tree :=
  (ask 66 (ask 17 (leaf 7) (leaf 5)) (ask 15 (leaf 5) (leaf 3)))

def part4_3417 : Tree :=
  (ask 26 (leaf 3) (leaf 2))

def part4_3418 : Tree :=
  (ask 10 (ask 15 (leaf 5) (leaf 3)) (ask 59 (ask 24 (leaf 5) (leaf 3)) (ask 31 (leaf 5) (leaf 7))))

def part4_3419 : Tree :=
  (ask 3 (ask 108 (ask 24 (ask 10 part4_3416 part4_360) (ask 18 part4_2413 (leaf 3))) (ask 8 (leaf 3) (ask 20 (leaf 3) part4_3417))) (ask 143 (leaf 3) (ask 38 (ask 5 (leaf 3) part4_3407) (ask 17 part4_968 part4_3418))))

def part4_3420 : Tree :=
  (ask 3 (leaf 5) (ask 11 (leaf 3) (leaf 2)))

def part4_3421 : Tree :=
  (ask 18 (leaf 5) (ask 33 (leaf 5) (leaf 3)))

def part4_3422 : Tree :=
  (ask 18 (ask 33 (leaf 5) (leaf 3)) (leaf 3))

def part4_3423 : Tree :=
  (ask 24 (ask 39 (leaf 5) (leaf 3)) (leaf 3))

def part4_3424 : Tree :=
  (ask 86 (ask 6 (leaf 5) (leaf 3)) (ask 37 (leaf 5) (ask 93 (leaf 5) (leaf 7))))

def part4_3425 : Tree :=
  (ask 21 (leaf 5) (ask 51 (leaf 5) (ask 13 (leaf 3) (leaf 2))))

def part4_3426 : Tree :=
  (ask 1 (leaf 3) (ask 13 (leaf 3) (leaf 2)))

def part4_3427 : Tree :=
  (ask 37 (ask 12 (leaf 5) (leaf 3)) (ask 44 (ask 24 (leaf 5) (leaf 3)) (ask 51 (leaf 5) (leaf 7))))

def part4_3428 : Tree :=
  (ask 170 (leaf 3) (ask 44 (ask 24 (leaf 5) (leaf 3)) (ask 72 (leaf 5) (leaf 7))))

def part4_3429 : Tree :=
  (ask 44 (leaf 5) (ask 184 (ask 24 (leaf 5) (leaf 3)) (leaf 7)))

def part4_3430 : Tree :=
  (ask 44 (ask 149 (ask 24 (leaf 5) (leaf 3)) (ask 30 (leaf 2) (leaf 7))) (ask 37 (ask 72 (leaf 5) (leaf 7)) (ask 51 (ask 86 (leaf 5) (leaf 7)) (ask 58 part4_1410 (leaf 7)))))

def part4_3431 : Tree :=
  (ask 23 (ask 170 (ask 5 (leaf 3) (ask 35 (leaf 3) part4_3420)) (ask 58 (ask 3 part4_3421 part4_3422) (ask 44 part4_3423 part4_3424))) (ask 16 (ask 156 (ask 1 part4_3425 part4_2115) (ask 100 part4_3426 part4_3427)) (ask 107 (ask 37 part4_2929 part4_3428) (ask 79 part4_3429 part4_3430))))

def part4_3432 : Tree :=
  (ask 33 (leaf 5) (ask 48 (leaf 5) (leaf 3)))

def part4_3433 : Tree :=
  (ask 108 (ask 45 (leaf 7) (ask 18 (leaf 5) (leaf 3))) (leaf 3))

def part4_3434 : Tree :=
  (ask 18 (leaf 5) (ask 48 (leaf 5) (ask 8 (leaf 3) (leaf 2))))

def part4_3435 : Tree :=
  (ask 33 (ask 48 (leaf 5) (leaf 3)) (leaf 3))

def part4_3436 : Tree :=
  (ask 78 (ask 92 (ask 15 (leaf 7) (leaf 3)) (ask 18 (leaf 5) (leaf 3))) (leaf 3))

def part4_3437 : Tree :=
  (ask 108 (leaf 5) (ask 31 (ask 6 (leaf 5) (leaf 3)) (ask 38 (ask 18 (leaf 5) (leaf 3)) (ask 24 (leaf 5) (leaf 7)))))

def part4_3438 : Tree :=
  (ask 62 (leaf 3) (ask 24 (leaf 5) (ask 8 (leaf 3) (leaf 2))))

def part4_3439 : Tree :=
  (ask 32 (leaf 3) (ask 6 (leaf 5) (ask 8 (leaf 3) (leaf 2))))

def part4_3440 : Tree :=
  (ask 177 (leaf 2) (ask 128 (ask 3 (leaf 5) (leaf 3)) (ask 135 (ask 10 (leaf 5) (leaf 2)) (leaf 7))))

def part4_3441 : Tree :=
  (ask 24 (leaf 5) (ask 54 (leaf 5) (ask 8 (leaf 3) (leaf 2))))

def part4_3442 : Tree :=
  (ask 107 (leaf 3) (ask 44 (ask 24 (leaf 5) (leaf 3)) (ask 16 (leaf 5) (ask 93 (leaf 5) (leaf 7)))))

def part4_3443 : Tree :=
  (ask 51 (leaf 5) (ask 121 (ask 6 (leaf 5) (leaf 3)) (ask 93 (leaf 5) (leaf 7))))

def part4_3444 : Tree :=
  (ask 163 (leaf 5) (leaf 7))

def part4_3445 : Tree :=
  (ask 93 (ask 128 (leaf 5) (ask 163 (leaf 5) (leaf 7))) (ask 44 (ask 79 (leaf 5) (ask 86 (leaf 3) (leaf 7))) (ask 51 (ask 86 (leaf 5) (leaf 7)) (ask 128 part4_3444 (leaf 7)))))

def part4_3446 : Tree :=
  (ask 58 (ask 3 (ask 198 (ask 18 (leaf 5) part4_3432) (ask 52 part4_3433 part4_3434)) (ask 17 (ask 18 part4_3435 (leaf 3)) (ask 22 part4_3436 part4_3437))) (ask 65 (ask 44 (ask 32 (leaf 3) part4_3438) (ask 86 part4_3439 part4_3440)) (ask 149 (ask 79 part4_3441 part4_3442) (ask 16 part4_3443 part4_3445))))

def part4_3447 : Tree :=
  (ask 21 (leaf 5) (ask 36 (leaf 5) (leaf 3)))

def part4_3448 : Tree :=
  (ask 6 (ask 21 (leaf 5) (ask 36 (leaf 5) (leaf 3))) (ask 21 (ask 36 (leaf 5) (leaf 3)) (leaf 3)))

def part4_3449 : Tree :=
  (ask 37 (leaf 3) (ask 184 (ask 39 (leaf 5) (ask 1 (leaf 3) (leaf 2))) (ask 121 (leaf 5) (leaf 7))))

def part4_3450 : Tree :=
  (ask 163 (leaf 3) (ask 79 (ask 24 (leaf 5) (leaf 3)) (ask 51 (leaf 5) (leaf 7))))

def part4_3451 : Tree :=
  (ask 44 (ask 24 (leaf 5) (ask 39 (leaf 5) (leaf 3))) (ask 142 (leaf 3) (ask 121 (ask 6 (leaf 5) (leaf 3)) (ask 149 (leaf 5) (leaf 7)))))

def part4_3452 : Tree :=
  (ask 149 (leaf 5) (leaf 7))

def part4_3453 : Tree :=
  (ask 121 (ask 156 (leaf 5) (leaf 7)) (leaf 7))

def part4_3454 : Tree :=
  (ask 51 (ask 121 (leaf 5) (ask 156 (leaf 5) (leaf 7))) (ask 58 (ask 163 (ask 3 (leaf 5) (leaf 3)) (leaf 7)) (ask 30 (ask 65 (leaf 5) (leaf 7)) (ask 44 part4_3452 part4_3453))))

def part4_3455 : Tree :=
  (ask 24 (leaf 5) (ask 39 (leaf 5) (ask 54 (leaf 5) (leaf 3))))

def part4_3456 : Tree :=
  (ask 184 (ask 24 (leaf 5) (ask 39 (leaf 5) (leaf 3))) (ask 12 (leaf 7) (ask 19 (leaf 5) (leaf 7))))

def part4_3457 : Tree :=
  (ask 184 (ask 17 (ask 3 (leaf 7) (leaf 5)) (leaf 5)) (ask 149 (ask 52 (leaf 7) (ask 4 (leaf 5) (leaf 3))) (leaf 7)))

def part4_3458 : Tree :=
  (ask 86 (leaf 5) (leaf 7))

def part4_3459 : Tree :=
  (ask 149 (ask 184 (leaf 5) (leaf 7)) (leaf 7))

def part4_3460 : Tree :=
  (ask 107 (ask 65 (leaf 3) (ask 86 (leaf 3) (leaf 7))) (ask 38 (ask 128 (ask 3 (leaf 5) (leaf 3)) (leaf 7)) (ask 30 (ask 65 (leaf 5) (leaf 7)) (ask 51 part4_3458 part4_3459))))

def part4_3461 : Tree :=
  (ask 121 (ask 8 (leaf 7) (ask 113 (leaf 7) (ask 11 (leaf 5) (leaf 3)))) (leaf 7))

def part4_3462 : Tree :=
  (ask 6 (leaf 5) (ask 4 (leaf 3) (leaf 2)))

def part4_3463 : Tree :=
  (ask 65 (leaf 5) (leaf 7))

def part4_3464 : Tree :=
  (ask 13 (ask 142 (ask 6 (ask 27 (leaf 7) (leaf 3)) (leaf 3)) (ask 132 (leaf 7) (ask 121 part4_3462 part4_1444))) (ask 51 (ask 86 (leaf 5) (ask 121 (leaf 5) (leaf 7))) (ask 34 (ask 79 part4_2847 (leaf 7)) (ask 30 part4_3463 part4_1431))))

def part4_3465 : Tree :=
  (ask 93 (ask 58 (leaf 5) (ask 128 (leaf 5) (leaf 7))) (ask 65 (ask 170 (ask 15 (leaf 5) (leaf 3)) (leaf 7)) (ask 58 (ask 128 (leaf 5) (leaf 7)) (ask 79 part4_3452 (leaf 7)))))

def part4_3466 : Tree :=
  (ask 184 (leaf 5) (leaf 7))

def part4_3467 : Tree :=
  (ask 93 (ask 128 (leaf 5) (leaf 7)) (leaf 7))

def part4_3468 : Tree :=
  (ask 5 (ask 65 (ask 100 (leaf 5) (leaf 7)) (leaf 7)) (ask 19 (ask 79 (ask 149 (leaf 5) (leaf 7)) (leaf 7)) (ask 51 (ask 86 part4_1440 (leaf 7)) (ask 58 part4_3467 (leaf 7)))))

def part4_3469 : Tree :=
  (ask 64 (ask 149 (ask 79 (leaf 5) (ask 184 (leaf 5) (leaf 7))) (ask 85 (ask 100 part4_604 (leaf 7)) (ask 79 part4_3466 (leaf 7)))) (ask 30 (ask 65 (ask 100 (leaf 5) part4_1422) (ask 100 part4_1422 (leaf 7))) (ask 37 (ask 72 part4_1007 (leaf 7)) (ask 12 (leaf 7) part4_3468))))

def part4_3470 : Tree :=
  (ask 16 (ask 86 (ask 51 (ask 6 (leaf 5) part4_3447) (ask 191 part4_3448 part4_3449)) (ask 37 (ask 58 (leaf 3) part4_3450) (ask 79 part4_3451 part4_3454))) (ask 44 (ask 79 (ask 149 part4_3455 part4_3456) (ask 24 part4_3457 part4_3460)) (ask 1 (ask 162 part4_3461 part4_3464) (ask 8 part4_3465 part4_3469))))

def part4_3471 : Tree :=
  (ask 9 (ask 30 (ask 37 (ask 2 part4_3311 part4_3321) (ask 142 part4_3332 part4_3343)) (ask 17 (ask 45 part4_3355 part4_3367) (ask 24 part4_3373 part4_3383))) (ask 114 (ask 39 (ask 25 part4_3390 part4_3397) (ask 144 part4_3406 part4_3415)) (ask 2 (ask 65 part4_3419 part4_3431) (ask 23 part4_3446 part4_3470))))

def part4_3472 : Tree :=
  (ask 55 (ask 48 (ask 20 (ask 62 part4_772 part4_773) (ask 90 (leaf 7) (leaf 5))) (ask 153 (leaf 7) (ask 9 (leaf 5) (leaf 3)))) (ask 20 (ask 90 (leaf 7) (leaf 5)) (leaf 5)))

def part4_3473 : Tree :=
  (ask 69 (ask 55 (ask 104 (leaf 7) (leaf 5)) (ask 22 (leaf 5) (leaf 3))) (leaf 5))

def part4_3474 : Tree :=
  (ask 48 (ask 69 (ask 20 (ask 62 (leaf 7) (leaf 5)) (leaf 5)) (ask 3 (leaf 5) (leaf 3))) (leaf 3))

def part4_3475 : Tree :=
  (ask 21 (leaf 5) (ask 3 (leaf 5) (ask 5 (leaf 3) (leaf 2))))

def part4_3476 : Tree :=
  (ask 27 (ask 55 (ask 48 (leaf 7) (leaf 5)) (ask 4 (leaf 5) (leaf 3))) (ask 9 (leaf 5) (ask 5 (leaf 3) (leaf 2))))

def part4_3477 : Tree :=
  (ask 1 (ask 16 (leaf 5) (leaf 3)) (leaf 3))

def part4_3478 : Tree :=
  (ask 1 (leaf 5) (ask 31 (leaf 5) (ask 5 (leaf 3) (leaf 2))))

def part4_3479 : Tree :=
  (ask 40 (ask 13 (ask 12 (ask 4 (leaf 7) (leaf 5)) (ask 3 (leaf 5) (leaf 3))) (ask 25 (leaf 5) (ask 17 (leaf 3) (leaf 2)))) (leaf 3))

def part4_3480 : Tree :=
  (ask 41 (ask 131 (ask 1 (leaf 5) (leaf 3)) (ask 13 (leaf 7) (leaf 2))) (leaf 2))

def part4_3481 : Tree :=
  (ask 17 (leaf 3) (ask 23 (leaf 3) (leaf 2)))

def part4_3482 : Tree :=
  (ask 5 (leaf 3) (ask 17 (leaf 3) (leaf 2)))

def part4_3483 : Tree :=
  (ask 83 (ask 13 (leaf 7) (ask 5 (leaf 3) (leaf 2))) (leaf 2))

def part4_3484 : Tree :=
  (ask 181 (ask 13 (ask 27 (ask 34 part4_3472 part4_3473) (ask 97 part4_3474 part4_3475)) (ask 83 (ask 34 part4_3476 part4_3477) (ask 11 part4_3478 part4_2067))) (ask 11 (ask 46 (ask 5 part4_3479 part4_3480) (ask 5 (leaf 3) part4_3481)) (ask 41 (ask 53 part4_3482 part4_3483) (ask 5 part4_1797 (leaf 2)))))

def part4_3485 : Tree :=
  (ask 12 (ask 61 (ask 33 (leaf 7) (leaf 5)) (ask 4 (leaf 5) (leaf 3))) (ask 9 (leaf 5) (leaf 3)))

def part4_3486 : Tree :=
  (ask 37 (leaf 5) (ask 11 (leaf 3) (leaf 2)))

def part4_3487 : Tree :=
  (ask 19 (leaf 5) (ask 11 (leaf 3) (leaf 2)))

def part4_3488 : Tree :=
  (ask 26 (ask 1 (leaf 5) (ask 11 (leaf 3) (leaf 2))) (ask 33 (ask 13 (leaf 5) (leaf 3)) (leaf 7)))

def part4_3489 : Tree :=
  (ask 5 (ask 40 (ask 145 (ask 19 part4_3485 part4_1768) (ask 11 (leaf 3) part4_3481)) (leaf 3)) (ask 47 (ask 35 (leaf 3) (ask 65 (leaf 3) part4_3486)) (ask 89 (ask 17 (leaf 3) part4_3487) (ask 40 (leaf 2) part4_3488))))

def part4_3490 : Tree :=
  (ask 15 (ask 22 (ask 8 (ask 29 (leaf 7) (leaf 5)) (leaf 5)) (ask 10 (leaf 5) (leaf 3))) (ask 21 (leaf 5) (leaf 3)))

def part4_3491 : Tree :=
  (ask 8 (leaf 3) (ask 20 (leaf 3) (leaf 2)))

def part4_3492 : Tree :=
  (ask 11 (leaf 3) (ask 17 (leaf 3) (ask 23 (leaf 3) (leaf 2))))

def part4_3493 : Tree :=
  (ask 13 (ask 3 (ask 28 (leaf 5) (leaf 3)) (leaf 3)) (leaf 3))

def part4_3494 : Tree :=
  (ask 113 (leaf 3) (ask 29 (ask 4 (leaf 5) (leaf 3)) (ask 15 (leaf 5) (ask 22 (leaf 5) (leaf 7)))))

def part4_3495 : Tree :=
  (ask 1 (ask 141 (ask 36 (ask 106 part4_3490 (leaf 3)) (ask 2 (leaf 3) part4_3491)) (leaf 3)) (ask 71 (leaf 3) (ask 176 (ask 5 (leaf 3) part4_3492) (ask 8 part4_3493 part4_3494))))

def part4_3496 : Tree :=
  (ask 101 (leaf 3) (ask 3 (leaf 5) (ask 5 (leaf 3) (leaf 2))))

def part4_3497 : Tree :=
  (ask 71 (leaf 3) (ask 15 (leaf 5) (ask 5 (leaf 3) (leaf 2))))

def part4_3498 : Tree :=
  (ask 5 (leaf 3) (ask 27 (leaf 5) (ask 11 (leaf 3) (leaf 2))))

def part4_3499 : Tree :=
  (ask 48 (leaf 2) (ask 209 (ask 9 (leaf 5) (leaf 3)) (ask 20 (leaf 2) (leaf 7))))

def part4_3500 : Tree :=
  (ask 88 (ask 46 (leaf 7) (ask 13 (leaf 5) (leaf 3))) (leaf 3))

def part4_3501 : Tree :=
  (ask 33 (ask 61 (leaf 7) (ask 13 (leaf 5) (leaf 3))) (leaf 3))

def part4_3502 : Tree :=
  (ask 188 (ask 3 (leaf 5) (ask 18 (leaf 5) (leaf 3))) (ask 1 (leaf 7) (ask 16 (leaf 7) (ask 21 (leaf 7) part4_896))))

def part4_3503 : Tree :=
  (ask 25 (leaf 5) (ask 55 (leaf 5) (ask 5 (leaf 3) (leaf 2))))

def part4_3504 : Tree :=
  (ask 188 (leaf 3) (ask 62 (ask 12 (leaf 5) (leaf 3)) (ask 34 (leaf 5) (ask 55 (leaf 5) (leaf 7)))))

def part4_3505 : Tree :=
  (ask 27 (leaf 5) (ask 104 (ask 9 (leaf 5) (leaf 3)) (ask 97 (leaf 5) (leaf 7))))

def part4_3506 : Tree :=
  (ask 34 (ask 69 (leaf 5) (ask 104 (leaf 5) (leaf 7))) (ask 13 (ask 48 (leaf 5) (leaf 7)) (ask 27 (ask 97 (leaf 5) (leaf 7)) (ask 55 part4_1872 part4_1256))))

def part4_3507 : Tree :=
  (ask 146 (ask 83 (ask 11 (leaf 3) (ask 71 (leaf 3) part4_3496)) (ask 125 (ask 11 (leaf 3) part4_3497) (ask 167 part4_3498 part4_3499))) (ask 83 (ask 11 (ask 18 part4_3500 (leaf 3)) (ask 26 part4_3501 part4_3502)) (ask 20 (ask 90 part4_3503 part4_3504) (ask 62 part4_3505 part4_3506))))

def part4_3508 : Tree :=
  (ask 187 (ask 19 (ask 33 (ask 26 (leaf 7) (leaf 5)) (ask 9 (leaf 5) (leaf 3))) (ask 22 (leaf 5) (leaf 3))) (ask 11 (leaf 3) (ask 17 (leaf 3) (leaf 2))))

def part4_3509 : Tree :=
  (ask 89 (ask 19 (leaf 7) (ask 61 (leaf 7) (ask 11 (leaf 3) (leaf 2)))) (ask 19 (ask 33 (leaf 7) (leaf 2)) (leaf 2)))

def part4_3510 : Tree :=
  (ask 75 (ask 117 (ask 19 (leaf 7) (leaf 3)) (ask 15 (leaf 5) (leaf 2))) (ask 11 (ask 17 (leaf 3) (leaf 2)) (leaf 2)))

def part4_3511 : Tree :=
  (ask 75 (ask 117 (ask 19 (leaf 7) (leaf 3)) (ask 10 (leaf 5) (leaf 3))) (ask 11 (leaf 3) (ask 17 (leaf 3) (leaf 2))))

def part4_3512 : Tree :=
  (ask 35 (ask 15 (leaf 5) (ask 45 (leaf 5) (ask 11 (leaf 3) (leaf 2)))) (ask 15 (ask 25 (leaf 5) (leaf 2)) (leaf 2)))

def part4_3513 : Tree :=
  (ask 47 (leaf 3) (ask 15 (leaf 5) (ask 11 (leaf 3) (leaf 2))))

def part4_3514 : Tree :=
  (ask 107 (leaf 3) (ask 25 (leaf 5) (ask 11 (leaf 3) (leaf 2))))

def part4_3515 : Tree :=
  (ask 47 (leaf 3) (ask 19 (leaf 5) (ask 11 (leaf 3) (leaf 2))))

def part4_3516 : Tree :=
  (ask 17 (leaf 3) (ask 1 (leaf 5) (ask 11 (leaf 3) (leaf 2))))

def part4_3517 : Tree :=
  (ask 70 (leaf 2) (ask 203 (ask 13 (leaf 5) (leaf 3)) (ask 28 (leaf 2) (leaf 7))))

def part4_3518 : Tree :=
  (ask 40 (ask 12 (ask 47 (ask 35 part4_3508 part4_3509) (ask 112 (leaf 2) part4_3510)) (ask 180 (ask 47 part4_3511 part4_3512) (ask 17 (leaf 3) part4_3513))) (ask 35 (ask 17 (leaf 3) (ask 47 (leaf 3) part4_3514)) (ask 119 (ask 17 (leaf 3) part4_3515) (ask 161 part4_3516 part4_3517))))

def part4_3519 : Tree :=
  (ask 17 (leaf 3) (ask 15 (leaf 5) (ask 11 (leaf 3) (leaf 2))))

def part4_3520 : Tree :=
  (ask 70 (leaf 2) (ask 56 (ask 1 (leaf 5) (ask 11 (leaf 3) (leaf 2))) (ask 28 (leaf 5) (ask 84 (leaf 5) (leaf 7)))))

def part4_3521 : Tree :=
  (ask 29 (ask 19 (leaf 5) (ask 79 (leaf 5) (ask 11 (leaf 3) (leaf 2)))) (ask 9 (ask 19 (leaf 5) (leaf 2)) (leaf 2)))

def part4_3522 : Tree :=
  (ask 47 (leaf 3) (ask 56 (ask 1 (leaf 5) (ask 11 (leaf 3) (leaf 2))) (ask 28 (leaf 5) (ask 84 (leaf 5) (leaf 7)))))

def part4_3523 : Tree :=
  (ask 124 (leaf 2) (ask 26 (ask 1 (leaf 5) (ask 11 (leaf 3) (leaf 2))) (ask 33 (ask 13 (leaf 5) (leaf 3)) (ask 47 (leaf 5) (leaf 7)))))

def part4_3524 : Tree :=
  (ask 33 (leaf 5) (leaf 7))

def part4_3525 : Tree :=
  (ask 65 (ask 47 (ask 16 (ask 9 (leaf 7) (leaf 3)) (leaf 3)) (ask 37 (leaf 7) (ask 79 (leaf 7) part4_411))) (ask 70 (leaf 2) (ask 26 (ask 1 (leaf 5) part4_411) (ask 19 (leaf 5) part4_3524))))

def part4_3526 : Tree :=
  (ask 26 (ask 61 (leaf 5) (ask 68 (ask 13 (leaf 5) part4_411) (ask 96 (leaf 5) (leaf 7)))) (ask 33 (ask 68 (leaf 5) (ask 103 (leaf 5) (leaf 7))) (ask 16 (ask 61 (leaf 5) (leaf 7)) (ask 68 part4_1892 (leaf 7)))))

def part4_3527 : Tree :=
  (ask 40 (ask 42 (ask 11 (ask 17 part4_2109 (leaf 2)) (leaf 2)) (ask 112 (ask 11 part4_1797 (leaf 2)) (ask 35 part4_3519 part4_3520))) (ask 89 (ask 35 (ask 17 (leaf 3) part4_3515) (ask 154 part4_3521 part4_3522)) (ask 12 (ask 70 (leaf 2) part4_3523) (ask 44 part4_3525 part4_3526))))

def part4_3528 : Tree :=
  (ask 66 (ask 52 (leaf 7) (ask 1 (leaf 5) (leaf 3))) (leaf 3))

def part4_3529 : Tree :=
  (ask 16 (ask 6 (leaf 5) (leaf 3)) (leaf 3))

def part4_3530 : Tree :=
  (ask 61 (leaf 5) (ask 91 (leaf 5) (ask 5 (leaf 3) (leaf 2))))

def part4_3531 : Tree :=
  (ask 11 (ask 1 (leaf 5) (ask 61 (leaf 5) (ask 5 (leaf 3) (leaf 2)))) (ask 1 (ask 21 (leaf 5) (leaf 2)) (leaf 2)))

def part4_3532 : Tree :=
  (ask 122 (ask 5 (leaf 3) (ask 11 (leaf 3) (leaf 2))) (ask 38 (ask 13 (leaf 5) (leaf 3)) (ask 10 (leaf 5) (ask 24 (leaf 5) part4_2307))))

def part4_3533 : Tree :=
  (ask 3 (ask 13 (leaf 5) (ask 23 (leaf 5) (leaf 2))) (ask 13 (ask 23 (leaf 5) (leaf 2)) (leaf 2)))

def part4_3534 : Tree :=
  (ask 98 (ask 3 (leaf 5) (ask 5 (leaf 3) (leaf 2))) (ask 21 (leaf 5) (ask 35 (leaf 5) (ask 84 (leaf 5) (leaf 7)))))

def part4_3535 : Tree :=
  (ask 112 (leaf 2) (ask 126 (ask 1 (leaf 5) (ask 3 (leaf 3) (leaf 2))) (ask 35 (leaf 5) (ask 154 (leaf 5) (leaf 7)))))

def part4_3536 : Tree :=
  (ask 119 (leaf 3) (leaf 7))

def part4_3537 : Tree :=
  (ask 70 (ask 10 (leaf 5) (ask 25 (leaf 5) (leaf 3))) (ask 98 (leaf 3) (ask 91 (leaf 5) (ask 175 (leaf 5) part4_3536))))

def part4_3538 : Tree :=
  (ask 105 (leaf 5) (leaf 7))

def part4_3539 : Tree :=
  (ask 119 (ask 154 (leaf 5) (leaf 7)) (leaf 7))

def part4_3540 : Tree :=
  (ask 91 (ask 21 (leaf 5) (ask 126 (leaf 5) (leaf 7))) (ask 98 (ask 203 (ask 13 (leaf 5) (leaf 3)) (ask 42 (leaf 2) (leaf 7))) (ask 21 (ask 126 (leaf 5) (leaf 7)) (ask 70 part4_3538 part4_3539))))

def part4_3541 : Tree :=
  (ask 161 (ask 17 (ask 136 (ask 126 part4_3478 part4_3528) (ask 1 part4_3529 (leaf 3))) (ask 31 (ask 1 (leaf 5) part4_3530) (ask 136 part4_3531 part4_3532))) (ask 28 (ask 42 (ask 3 part4_1798 (leaf 2)) (ask 168 part4_3533 part4_3534)) (ask 84 (ask 119 part4_3392 part4_3535) (ask 35 part4_3537 part4_3540))))

def part4_3542 : Tree :=
  (ask 19 (leaf 5) (ask 29 (leaf 5) (leaf 2)))

def part4_3543 : Tree :=
  (ask 29 (leaf 5) (ask 59 (leaf 5) (ask 3 (leaf 3) (leaf 2))))

def part4_3544 : Tree :=
  (ask 42 (leaf 2) (ask 28 (ask 3 (leaf 5) (leaf 2)) (ask 35 (leaf 5) (ask 2 (leaf 7) part4_2238))))

def part4_3545 : Tree :=
  (ask 13 (leaf 5) (ask 43 (leaf 5) (ask 3 (leaf 3) (leaf 2))))

def part4_3546 : Tree :=
  (ask 42 (leaf 3) (ask 63 (ask 13 (leaf 5) (leaf 3)) (ask 35 (leaf 5) (ask 119 (leaf 5) (leaf 7)))))

def part4_3547 : Tree :=
  (ask 70 (leaf 5) (ask 119 (ask 4 (leaf 5) (leaf 3)) (ask 105 (leaf 5) (leaf 7))))

def part4_3548 : Tree :=
  (ask 189 (ask 2 (leaf 7) (ask 9 (leaf 5) (leaf 7))) (leaf 7))

def part4_3549 : Tree :=
  (ask 119 (ask 189 (leaf 5) (ask 2 (leaf 7) (ask 9 (leaf 5) (leaf 7)))) (ask 21 (ask 126 (ask 1 (leaf 5) (leaf 3)) (leaf 7)) (ask 28 (ask 63 (leaf 5) (leaf 7)) (ask 70 part4_3538 part4_3548))))

def part4_3550 : Tree :=
  (ask 133 (leaf 5) (ask 35 (ask 10 (leaf 5) (leaf 3)) (ask 168 (leaf 5) (leaf 7))))

def part4_3551 : Tree :=
  (ask 105 (ask 10 (leaf 5) (ask 25 (leaf 5) (leaf 3))) (ask 119 (leaf 3) (ask 203 (ask 3 (leaf 5) (leaf 3)) (ask 70 (leaf 5) (leaf 7)))))

def part4_3552 : Tree :=
  (ask 28 (leaf 2) (leaf 7))

def part4_3553 : Tree :=
  (ask 91 (leaf 5) (leaf 7))

def part4_3554 : Tree :=
  (ask 28 (ask 168 (leaf 5) (leaf 7)) (ask 70 (ask 105 (leaf 5) (leaf 7)) (leaf 7)))

def part4_3555 : Tree :=
  (ask 133 (ask 28 (leaf 5) (ask 168 (leaf 5) (leaf 7))) (ask 2 (ask 9 (leaf 7) (ask 119 (leaf 3) part4_3552)) (ask 9 (ask 119 (leaf 5) (leaf 7)) (ask 21 part4_3553 part4_3554))))

def part4_3556 : Tree :=
  (ask 105 (leaf 5) (ask 175 (leaf 5) (ask 2 (leaf 7) (ask 30 (leaf 5) (leaf 7)))))

def part4_3557 : Tree :=
  (ask 63 (leaf 5) (leaf 7))

def part4_3558 : Tree :=
  (ask 105 (ask 2 (leaf 7) (ask 30 (leaf 5) (leaf 7))) (leaf 7))

def part4_3559 : Tree :=
  (ask 175 (ask 105 (leaf 5) (ask 2 (leaf 7) (ask 30 (leaf 5) (leaf 7)))) (ask 119 (ask 154 (leaf 5) (ask 161 (leaf 3) (leaf 7))) (ask 21 (ask 91 (leaf 5) (leaf 7)) (ask 28 part4_3557 part4_3558))))

def part4_3560 : Tree :=
  (ask 70 (ask 105 (leaf 5) (leaf 7)) (ask 119 (ask 154 (leaf 5) (leaf 7)) (leaf 7)))

def part4_3561 : Tree :=
  (ask 92 (ask 21 (ask 22 (leaf 7) (ask 57 (leaf 7) (leaf 5))) (leaf 7)) (ask 161 (ask 21 (leaf 5) (ask 91 (leaf 5) (leaf 7))) (ask 28 (ask 133 part4_286 (leaf 7)) (ask 21 part4_3553 part4_3560))))

def part4_3562 : Tree :=
  (ask 133 (leaf 5) (leaf 7))

def part4_3563 : Tree :=
  (ask 119 (leaf 5) (leaf 7))

def part4_3564 : Tree :=
  (ask 63 (ask 133 (leaf 5) (leaf 7)) (leaf 7))

def part4_3565 : Tree :=
  (ask 189 (leaf 5) (ask 29 (leaf 5) (leaf 7)))

def part4_3566 : Tree :=
  (ask 189 (ask 29 (leaf 5) (leaf 7)) (leaf 7))

def part4_3567 : Tree :=
  (ask 105 (ask 175 (leaf 5) (leaf 7)) (leaf 7))

def part4_3568 : Tree :=
  (ask 9 (ask 154 (ask 189 (leaf 5) (leaf 7)) (leaf 7)) (ask 16 (ask 21 (ask 91 (leaf 5) (leaf 7)) (leaf 7)) (ask 28 (ask 63 part4_3562 (leaf 7)) (ask 70 part4_3567 (leaf 7)))))

def part4_3569 : Tree :=
  (ask 15 (ask 70 (ask 105 (leaf 5) (ask 175 (leaf 5) (leaf 7))) (ask 63 (ask 168 part4_59 (leaf 7)) (ask 105 part4_2045 part4_3539))) (ask 8 (ask 28 (ask 63 (leaf 5) part4_3562) (ask 29 part4_3563 part4_3564)) (ask 119 (ask 154 part4_3565 part4_3566) (ask 2 (leaf 7) part4_3568))))

def part4_3570 : Tree :=
  (ask 84 (ask 154 (ask 119 (ask 9 (leaf 5) part4_3542) (ask 189 part4_3543 part4_3544)) (ask 168 (ask 98 part4_3545 part4_3546) (ask 35 part4_3547 part4_3549))) (ask 98 (ask 63 (ask 28 (leaf 5) part4_3550) (ask 35 part4_3551 part4_3555)) (ask 35 (ask 70 part4_3556 part4_3559) (ask 1 part4_3561 part4_3569))))

def part4_3571 : Tree :=
  (ask 25 (ask 9 (ask 18 (ask 30 part4_2371 (leaf 5)) (leaf 5)) (ask 6 (leaf 5) (leaf 3))) (ask 1 (leaf 5) (ask 31 (leaf 5) (ask 5 (leaf 3) (leaf 2)))))

def part4_3572 : Tree :=
  (ask 17 (ask 5 (leaf 3) (ask 37 (leaf 5) (ask 23 (leaf 3) (leaf 2)))) (ask 41 (ask 1 (leaf 5) (ask 5 (leaf 3) (leaf 2))) (leaf 2)))

def part4_3573 : Tree :=
  (ask 31 (leaf 5) (ask 61 (leaf 5) (ask 5 (leaf 3) (leaf 2))))

def part4_3574 : Tree :=
  (ask 51 (ask 65 (leaf 7) (ask 1 (leaf 5) (leaf 2))) (leaf 2))

def part4_3575 : Tree :=
  (ask 21 (ask 31 (leaf 5) (leaf 2)) (leaf 2))

def part4_3576 : Tree :=
  (ask 21 (leaf 5) (ask 31 (leaf 5) (leaf 2)))

def part4_3577 : Tree :=
  (ask 31 (leaf 5) (ask 61 (leaf 5) (ask 3 (leaf 3) (leaf 2))))

def part4_3578 : Tree :=
  (ask 30 (leaf 2) (ask 16 (ask 1 (leaf 5) (leaf 2)) (ask 9 (leaf 5) (ask 23 (leaf 5) (leaf 7)))))

def part4_3579 : Tree :=
  (ask 2 (ask 11 (ask 170 (ask 151 part4_3571 part4_3572) (ask 1 (leaf 5) part4_3573)) (ask 191 (ask 100 part4_3574 part4_3478) (ask 1 part4_3575 (leaf 2)))) (ask 121 (ask 1 (leaf 5) (ask 11 (leaf 5) part4_3576)) (ask 51 (ask 1 (leaf 5) part4_3577) (ask 191 part4_3478 part4_3578))))

def part4_3580 : Tree :=
  (ask 31 (leaf 5) (ask 46 (leaf 5) (leaf 3)))

def part4_3581 : Tree :=
  (ask 121 (ask 37 (leaf 7) (ask 1 (leaf 5) (leaf 3))) (leaf 3))

def part4_3582 : Tree :=
  (ask 1 (leaf 5) (ask 31 (leaf 5) (ask 3 (leaf 3) (leaf 2))))

def part4_3583 : Tree :=
  (ask 31 (ask 46 (leaf 5) (leaf 3)) (leaf 3))

def part4_3584 : Tree :=
  (ask 61 (ask 75 (ask 19 (leaf 7) (leaf 3)) (ask 1 (leaf 5) (leaf 3))) (leaf 3))

def part4_3585 : Tree :=
  (ask 121 (leaf 5) (ask 9 (ask 4 (leaf 5) (leaf 3)) (ask 23 (ask 13 (leaf 5) (leaf 3)) (ask 51 (leaf 5) (leaf 7)))))

def part4_3586 : Tree :=
  (ask 5 (leaf 3) (ask 37 (leaf 5) (ask 11 (leaf 3) (leaf 2))))

def part4_3587 : Tree :=
  (ask 70 (leaf 2) (ask 98 (ask 13 (leaf 5) (ask 5 (leaf 3) (leaf 2))) (ask 84 (leaf 5) (ask 91 (leaf 5) (leaf 7)))))

def part4_3588 : Tree :=
  (ask 35 (leaf 3) (ask 119 (ask 4 (leaf 5) (leaf 3)) (ask 28 (leaf 5) (ask 91 (leaf 5) (leaf 7)))))

def part4_3589 : Tree :=
  (ask 154 (leaf 5) (ask 189 (ask 4 (leaf 5) (leaf 3)) (ask 91 (leaf 5) (leaf 7))))

def part4_3590 : Tree :=
  (ask 91 (ask 161 (leaf 5) (ask 2 (leaf 7) (ask 16 (leaf 5) (leaf 7)))) (ask 119 (ask 154 (leaf 5) (ask 35 (leaf 3) (leaf 7))) (ask 28 (ask 63 (leaf 5) (leaf 7)) (ask 161 part4_3098 (leaf 7)))))

def part4_3591 : Tree :=
  (ask 21 (ask 16 (ask 91 (ask 1 (leaf 5) part4_3580) (ask 65 part4_3581 part4_3582)) (ask 30 (ask 1 part4_3583 (leaf 3)) (ask 5 part4_3584 part4_3585))) (ask 182 (ask 35 (ask 5 (leaf 3) part4_3407) (ask 77 part4_3586 part4_3587)) (ask 98 (ask 168 part4_1809 part4_3588) (ask 84 part4_3589 part4_3590))))

def part4_3592 : Tree :=
  (ask 12 (ask 22 (leaf 5) (leaf 3)) (leaf 3))

def part4_3593 : Tree :=
  (ask 4 (ask 9 (leaf 5) (leaf 3)) (leaf 3))

def part4_3594 : Tree :=
  (ask 1 (ask 6 (leaf 5) (leaf 3)) (leaf 3))

def part4_3595 : Tree :=
  (ask 203 (ask 3 (leaf 5) (leaf 3)) (ask 28 (leaf 2) (leaf 7)))

def part4_3596 : Tree :=
  (ask 82 (ask 40 (leaf 7) (ask 22 (leaf 5) (leaf 3))) (leaf 3))

def part4_3597 : Tree :=
  (ask 37 (ask 30 (leaf 7) (ask 12 (leaf 5) (leaf 3))) (leaf 3))

def part4_3598 : Tree :=
  (ask 2 (ask 27 (leaf 5) (ask 57 (leaf 5) (ask 11 (leaf 3) (leaf 2)))) (ask 10 (leaf 7) (ask 15 (leaf 7) (ask 20 (leaf 7) part4_2469))))

def part4_3599 : Tree :=
  (ask 5 (ask 3 (ask 13 (leaf 5) (leaf 3)) (leaf 3)) (ask 3 (leaf 5) (ask 33 (leaf 5) (ask 11 (leaf 3) (leaf 2)))))

end TetraStereo.Combinatorics.Universal.Recover.Adaptive
