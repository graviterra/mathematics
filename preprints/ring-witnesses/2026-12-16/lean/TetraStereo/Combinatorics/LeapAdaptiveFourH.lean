import TetraStereo.Combinatorics.LeapAdaptiveFourG

/-! # Subtrees for the four-error query strategy, part 8 -/
namespace TetraStereo.Combinatorics.Universal.Recover.Adaptive
open Tree

def part4_4200 : Tree :=
  (ask 51 (ask 156 (ask 1 (leaf 5) (leaf 3)) (leaf 7)) (leaf 7))

def part4_4201 : Tree :=
  (ask 11 (ask 56 (ask 91 (leaf 5) (leaf 7)) (leaf 7)) (ask 18 (ask 63 (ask 98 (leaf 5) (leaf 7)) (leaf 7)) (ask 42 (ask 77 part4_3866 (leaf 7)) (ask 70 part4_4099 (leaf 7)))))

def part4_4202 : Tree :=
  (ask 30 (ask 10 (ask 70 (ask 24 part4_2667 (leaf 5)) (ask 105 part4_4193 (leaf 7))) (ask 84 (ask 42 (leaf 3) part4_4194) (ask 3 part4_4195 part4_4196))) (ask 23 (ask 133 (ask 63 (leaf 5) part4_3687) (ask 86 part4_4197 part4_4198)) (ask 126 (ask 91 part4_4199 part4_4200) (ask 4 (leaf 7) part4_4201))))

def part4_4203 : Tree :=
  (ask 19 (ask 26 (ask 33 (leaf 7) (ask 138 (leaf 7) part4_4176)) (ask 131 (ask 40 (leaf 7) part4_4177) (ask 61 part4_4178 part4_4180))) (ask 124 (ask 61 (ask 33 (leaf 7) part4_4181) (ask 166 part4_4182 part4_4183)) (ask 112 (ask 42 part4_4184 part4_4186) (ask 2 part4_4192 part4_4202))))

def part4_4204 : Tree :=
  (ask 39 (leaf 7) (ask 6 (leaf 5) (leaf 3)))

def part4_4205 : Tree :=
  (ask 18 (ask 39 (leaf 7) (ask 144 (leaf 7) (ask 60 (leaf 7) part4_211))) (ask 91 (ask 126 (leaf 5) (ask 186 part4_84 part4_1551)) (ask 81 (ask 123 (leaf 7) part4_4204) (ask 39 part4_2443 (leaf 3)))))

def part4_4206 : Tree :=
  (ask 77 (ask 4 (ask 18 (ask 25 (leaf 7) (leaf 3)) (leaf 3)) (leaf 3)) (ask 182 (ask 4 (ask 18 (leaf 7) (leaf 3)) (leaf 3)) (ask 56 (ask 67 (leaf 7) part4_472) (leaf 7))))

def part4_4207 : Tree :=
  (ask 196 (leaf 5) (ask 56 (ask 1 (leaf 5) (ask 16 (leaf 5) (leaf 3))) (ask 91 (ask 6 (leaf 5) (leaf 2)) (leaf 7))))

def part4_4208 : Tree :=
  (ask 70 (ask 105 (leaf 5) (leaf 7)) (ask 91 (ask 196 (leaf 5) (leaf 7)) (leaf 7)))

def part4_4209 : Tree :=
  (ask 56 (ask 91 (ask 6 (leaf 5) (ask 36 (leaf 5) part4_1551)) (ask 77 (leaf 3) (ask 196 (leaf 5) part4_3683))) (ask 147 (ask 49 (leaf 2) (ask 63 (leaf 2) (leaf 7))) (ask 119 (ask 189 part4_305 part4_3614) (ask 63 part4_3687 part4_4208))))

def part4_4210 : Tree :=
  (ask 49 (ask 18 (leaf 7) (ask 53 (leaf 7) (ask 88 (leaf 7) (leaf 5)))) (leaf 7))

def part4_4211 : Tree :=
  (ask 109 (leaf 7) (ask 56 (ask 91 (leaf 5) (ask 77 (leaf 3) (leaf 7))) (ask 42 (ask 77 (leaf 5) (leaf 7)) (ask 63 part4_3687 part4_4056))))

def part4_4212 : Tree :=
  (ask 2 (leaf 7) (leaf 5))

def part4_4213 : Tree :=
  (ask 87 (leaf 7) (ask 18 (leaf 5) (leaf 3)))

def part4_4214 : Tree :=
  (ask 98 (ask 18 (leaf 5) (leaf 3)) (leaf 7))

def part4_4215 : Tree :=
  (ask 49 (ask 84 (leaf 5) (leaf 7)) (ask 56 (ask 91 (leaf 5) (leaf 7)) (ask 70 (ask 105 (leaf 5) (leaf 7)) (leaf 7))))

def part4_4216 : Tree :=
  (ask 177 (ask 203 (ask 72 (leaf 7) (ask 198 part4_4212 part4_1551)) (leaf 7)) (ask 3 (ask 63 (ask 17 part4_335 (leaf 5)) (ask 98 part4_4213 (leaf 7))) (ask 77 (ask 56 (leaf 3) part4_3683) (ask 38 part4_4214 part4_4215))))

def part4_4217 : Tree :=
  (ask 140 (ask 15 (leaf 5) (leaf 3)) (leaf 7))

def part4_4218 : Tree :=
  (ask 49 (ask 119 (leaf 5) (leaf 7)) (leaf 7))

def part4_4219 : Tree :=
  (ask 140 (leaf 5) (ask 175 (leaf 5) (leaf 7)))

def part4_4220 : Tree :=
  (ask 140 (ask 175 (leaf 5) (leaf 7)) (leaf 7))

def part4_4221 : Tree :=
  (ask 3 (ask 63 (ask 98 (leaf 5) (leaf 7)) (leaf 7)) (ask 10 (ask 105 (ask 140 (leaf 5) (leaf 7)) (leaf 7)) (ask 49 (ask 84 part4_3563 (leaf 7)) (ask 56 part4_4165 (leaf 7)))))

def part4_4222 : Tree :=
  (ask 16 (ask 126 (ask 56 (leaf 5) (ask 91 (leaf 5) (leaf 7))) (ask 49 (ask 154 part4_387 (leaf 7)) (ask 56 part4_3553 part4_4056))) (ask 44 (ask 84 (ask 49 (leaf 5) part4_3563) (ask 65 part4_4217 part4_4218)) (ask 70 (ask 105 part4_4219 part4_4220) (ask 17 (leaf 7) part4_4221))))

def part4_4223 : Tree :=
  (ask 70 (leaf 5) (ask 175 (leaf 5) (ask 1 (leaf 7) (ask 15 (leaf 5) (leaf 7)))))

def part4_4224 : Tree :=
  (ask 70 (ask 175 (ask 15 (leaf 5) (ask 30 (leaf 5) (leaf 3))) (ask 1 (leaf 7) (ask 15 (leaf 5) (leaf 7)))) (ask 98 (ask 203 (ask 3 (leaf 5) (leaf 3)) (leaf 7)) (ask 49 (ask 84 (leaf 5) (leaf 7)) (ask 175 part4_2080 (leaf 7)))))

def part4_4225 : Tree :=
  (ask 154 (ask 84 (ask 29 (leaf 5) (ask 44 (leaf 5) (leaf 3))) (ask 91 (leaf 3) (ask 189 (leaf 5) part4_3705))) (ask 133 (ask 63 (ask 8 (leaf 5) (leaf 2)) (ask 70 (leaf 3) (leaf 7))) (ask 70 (ask 105 (leaf 5) (leaf 7)) (ask 84 part4_3563 (leaf 7)))))

def part4_4226 : Tree :=
  (ask 84 (ask 119 (ask 154 (leaf 5) (leaf 7)) (leaf 7)) (ask 98 (ask 133 (ask 168 (leaf 5) (leaf 7)) (leaf 7)) (ask 105 (ask 175 part4_2080 (leaf 7)) (leaf 7))))

def part4_4227 : Tree :=
  (ask 70 (ask 105 (ask 175 (leaf 5) (ask 1 (leaf 7) part4_2178)) (ask 133 (ask 63 (leaf 5) part4_3702) (ask 175 part4_2080 (leaf 7)))) (ask 63 (ask 98 (ask 133 (leaf 5) part4_3703) (ask 133 part4_3703 (leaf 7))) (ask 42 (ask 77 part4_3652 (leaf 7)) (ask 56 part4_4165 part4_4226))))

def part4_4228 : Tree :=
  (ask 133 (ask 98 (leaf 5) (ask 168 (leaf 5) (ask 203 (leaf 5) (leaf 7)))) (ask 168 (ask 98 (leaf 5) (ask 203 (leaf 5) (leaf 7))) (ask 74 (ask 119 part4_360 (leaf 7)) (ask 98 part4_3647 (leaf 7)))))

def part4_4229 : Tree :=
  (ask 189 (leaf 5) (ask 56 (leaf 3) (leaf 7)))

def part4_4230 : Tree :=
  (ask 9 (ask 49 (ask 84 (leaf 5) (leaf 7)) (leaf 7)) (ask 16 (ask 56 (ask 91 (leaf 5) (leaf 7)) (leaf 7)) (ask 70 (ask 105 part4_3812 (leaf 7)) (ask 98 part4_3611 (leaf 7)))))

def part4_4231 : Tree :=
  (ask 74 (ask 98 (ask 56 (leaf 3) (ask 119 part4_387 part4_3562)) (ask 84 (ask 49 (leaf 5) part4_3563) (ask 119 part4_4229 (leaf 7)))) (ask 158 (ask 168 (ask 98 (leaf 5) part4_3562) (ask 98 part4_4111 (leaf 7))) (ask 42 (ask 77 part4_3652 (leaf 7)) (ask 2 (leaf 7) part4_4230))))

def part4_4232 : Tree :=
  (ask 154 (ask 9 (leaf 5) (leaf 3)) (leaf 7))

def part4_4233 : Tree :=
  (ask 9 (ask 49 (ask 119 (leaf 5) (leaf 7)) (leaf 7)) (ask 16 (ask 56 (ask 91 (leaf 5) (leaf 7)) (leaf 7)) (ask 63 (ask 98 part4_3562 (leaf 7)) (ask 70 part4_4099 (leaf 7)))))

def part4_4234 : Tree :=
  (ask 84 (ask 49 (ask 119 (leaf 5) (ask 154 (leaf 5) part4_3623)) (ask 119 (ask 154 (leaf 5) part4_3623) (ask 154 part4_3623 (leaf 7)))) (ask 109 (ask 189 (ask 49 (leaf 5) part4_3563) (ask 49 part4_4232 (leaf 7))) (ask 42 (ask 77 part4_3652 (leaf 7)) (ask 2 (leaf 7) part4_4233))))

def part4_4235 : Tree :=
  (ask 207 (ask 22 (leaf 5) (leaf 3)) (leaf 7))

def part4_4236 : Tree :=
  (ask 2 (ask 77 (ask 112 (leaf 5) (leaf 7)) (leaf 7)) (ask 16 (ask 56 (ask 91 (leaf 5) (leaf 7)) (leaf 7)) (ask 63 (ask 98 part4_3562 (leaf 7)) (ask 70 part4_4099 (leaf 7)))))

def part4_4237 : Tree :=
  (ask 116 (ask 196 (leaf 5) (ask 77 (leaf 3) (leaf 7))) (leaf 7))

def part4_4238 : Tree :=
  (ask 9 (ask 49 (ask 84 (leaf 5) (leaf 7)) (leaf 7)) (ask 16 (ask 91 (ask 126 (leaf 5) (leaf 7)) (leaf 7)) (ask 63 (ask 98 part4_3562 (leaf 7)) (ask 70 part4_4099 (leaf 7)))))

def part4_4239 : Tree :=
  (ask 119 (ask 154 (leaf 5) (ask 189 (leaf 5) (leaf 7))) (ask 154 (ask 189 (leaf 5) (leaf 7)) (leaf 7)))

def part4_4240 : Tree :=
  (ask 63 (ask 98 (ask 133 (leaf 5) (leaf 7)) (leaf 7)) (ask 70 (ask 105 (ask 140 (leaf 5) (leaf 7)) (leaf 7)) (ask 119 (ask 154 part4_3623 (leaf 7)) (leaf 7))))

def part4_4241 : Tree :=
  (ask 98 (ask 133 (ask 168 (leaf 5) (ask 203 (leaf 5) (leaf 7))) (ask 168 (ask 203 (leaf 5) (leaf 7)) (leaf 7))) (ask 70 (ask 105 (ask 140 (leaf 5) (leaf 7)) (leaf 7)) (ask 133 (ask 168 part4_3647 (leaf 7)) (leaf 7))))

def part4_4242 : Tree :=
  (ask 84 (ask 119 (ask 154 (leaf 5) (leaf 7)) (leaf 7)) (leaf 7))

def part4_4243 : Tree :=
  (ask 175 (ask 30 (leaf 5) (leaf 7)) (leaf 7))

def part4_4244 : Tree :=
  (ask 16 (ask 91 (ask 126 (ask 161 (leaf 5) (leaf 7)) (leaf 7)) (leaf 7)) (ask 23 (ask 98 (ask 133 part4_3703 (leaf 7)) (leaf 7)) (ask 105 (ask 140 part4_4243 (leaf 7)) (leaf 7))))

def part4_4245 : Tree :=
  (ask 70 (ask 105 (ask 140 (ask 175 (leaf 5) part4_3166) (ask 175 part4_3166 (leaf 7))) (ask 140 (ask 175 part4_3166 (leaf 7)) (leaf 7))) (ask 77 (ask 112 (ask 147 part4_3728 (leaf 7)) (leaf 7)) (ask 2 (leaf 7) (ask 9 part4_4242 part4_4244))))

def part4_4246 : Tree :=
  (ask 42 (ask 147 (ask 67 (ask 77 (leaf 5) part4_3652) (ask 102 part4_4235 (leaf 7))) (ask 49 (ask 84 part4_2836 (leaf 7)) (ask 9 (leaf 7) part4_4236))) (ask 56 (ask 161 (ask 91 part4_2965 part4_4237) (ask 2 (leaf 7) part4_4238)) (ask 49 (ask 84 part4_4239 part4_4240) (ask 63 part4_4241 part4_4245))))

def part4_4247 : Tree :=
  (ask 11 (ask 161 (ask 32 (ask 151 part4_4205 part4_4206) (ask 126 part4_4207 part4_4209)) (ask 102 (ask 4 part4_4210 part4_4211) (ask 23 part4_4216 part4_4222))) (ask 25 (ask 140 (ask 105 part4_4223 part4_4224) (ask 49 part4_4225 part4_4227)) (ask 53 (ask 63 part4_4228 part4_4231) (ask 4 part4_4234 part4_4246))))

def part4_4248 : Tree :=
  (ask 92 (leaf 7) (ask 197 (leaf 7) (ask 70 (ask 20 (leaf 5) (leaf 3)) (ask 56 (leaf 5) part4_3557))))

def part4_4249 : Tree :=
  (ask 204 (leaf 7) (ask 92 (leaf 7) (ask 91 (ask 6 (leaf 5) part4_310) (ask 63 (leaf 5) (leaf 7)))))

def part4_4250 : Tree :=
  (ask 57 (leaf 7) (ask 162 (leaf 7) (ask 49 (ask 9 (leaf 5) (leaf 3)) (ask 56 part4_211 part4_3557))))

def part4_4251 : Tree :=
  (ask 91 (ask 126 (ask 6 (leaf 5) (ask 36 (leaf 5) (leaf 3))) (ask 70 (leaf 3) (ask 133 part4_220 part4_4117))) (ask 63 (ask 98 (leaf 5) (ask 133 (leaf 5) (leaf 7))) (ask 61 (ask 196 part4_211 (leaf 7)) (ask 42 part4_3666 part4_3696))))

def part4_4252 : Tree :=
  (ask 15 (leaf 7) (leaf 5))

def part4_4253 : Tree :=
  (ask 134 (leaf 7) (ask 11 (leaf 5) (leaf 3)))

def part4_4254 : Tree :=
  (ask 50 (leaf 7) (leaf 3))

def part4_4255 : Tree :=
  (ask 61 (ask 161 (ask 56 (leaf 5) (ask 176 part4_4252 part4_310)) (ask 36 (ask 29 (leaf 7) part4_4253) (ask 29 part4_4254 (leaf 3)))) (ask 29 (leaf 7) (ask 134 (leaf 7) (ask 50 (leaf 7) part4_314))))

def part4_4256 : Tree :=
  (ask 49 (ask 15 (ask 29 (ask 36 (leaf 7) (leaf 3)) (leaf 3)) (leaf 3)) (ask 154 (ask 15 (ask 29 (leaf 7) (leaf 3)) (leaf 3)) (ask 196 (ask 29 (leaf 7) part4_314) (leaf 7))))

def part4_4257 : Tree :=
  (ask 126 (leaf 5) (ask 96 (leaf 5) (ask 196 (ask 6 (leaf 5) (leaf 3)) (ask 35 (leaf 2) (leaf 7)))))

def part4_4258 : Tree :=
  (ask 42 (ask 77 (leaf 5) (leaf 7)) (ask 126 (ask 161 (leaf 5) (leaf 7)) (leaf 7)))

def part4_4259 : Tree :=
  (ask 196 (ask 161 (ask 26 (leaf 5) (ask 86 (leaf 5) part4_310)) (ask 133 (leaf 3) (ask 61 part4_314 (leaf 7)))) (ask 203 (ask 35 (leaf 2) (ask 49 (leaf 2) (leaf 7))) (ask 19 (ask 154 part4_1088 part4_3916) (ask 35 part4_3880 part4_4258))))

def part4_4260 : Tree :=
  (ask 49 (ask 15 (leaf 7) (ask 50 (leaf 7) (ask 120 (leaf 7) (leaf 5)))) (leaf 7))

def part4_4261 : Tree :=
  (ask 134 (leaf 7) (ask 12 (ask 42 (ask 2 (leaf 5) (leaf 3)) (leaf 7)) (ask 70 (ask 175 part4_488 (leaf 7)) (ask 56 part4_3651 part4_4198))))

def part4_4262 : Tree :=
  (ask 56 (ask 126 (leaf 5) (leaf 7)) (leaf 7))

def part4_4263 : Tree :=
  (ask 154 (ask 84 (ask 29 (leaf 5) (ask 44 (leaf 5) (leaf 3))) (ask 133 (leaf 3) (ask 49 part4_387 (leaf 7)))) (ask 49 (ask 119 (ask 4 (leaf 5) (leaf 2)) (ask 70 (leaf 3) (leaf 7))) (ask 35 (ask 70 (leaf 5) (leaf 7)) (ask 42 part4_3666 part4_4262))))

def part4_4264 : Tree :=
  (ask 10 (ask 35 (ask 70 (leaf 5) (leaf 7)) (leaf 7)) (ask 17 (ask 77 (ask 112 (leaf 5) (leaf 7)) (leaf 7)) (ask 49 (ask 84 part4_3563 (leaf 7)) (ask 126 part4_3624 (leaf 7)))))

def part4_4265 : Tree :=
  (ask 40 (ask 35 (ask 70 (leaf 5) (ask 105 (leaf 5) (leaf 7))) (ask 61 (ask 196 part4_314 (leaf 7)) (ask 42 part4_3666 part4_4056))) (ask 42 (ask 77 (ask 112 (leaf 5) part4_3866) (ask 56 part4_3651 part4_3695)) (ask 56 (ask 126 part4_3904 part4_3624) (ask 3 (leaf 7) part4_4264))))

def part4_4266 : Tree :=
  (ask 8 (ask 120 (ask 29 (leaf 7) (ask 134 (leaf 7) part4_4248)) (ask 15 (ask 162 (leaf 7) part4_4249) (ask 29 part4_4250 part4_4251))) (ask 91 (ask 148 (ask 141 part4_4255 part4_4256) (ask 56 part4_4257 part4_4259)) (ask 78 (ask 29 part4_4260 part4_4261) (ask 19 part4_4263 part4_4265))))

def part4_4267 : Tree :=
  (ask 196 (leaf 5) (ask 26 (leaf 5) (ask 61 (leaf 5) (leaf 7))))

def part4_4268 : Tree :=
  (ask 96 (leaf 5) (ask 201 (leaf 5) (ask 26 (ask 6 (leaf 5) (leaf 3)) (leaf 7))))

def part4_4269 : Tree :=
  (ask 26 (ask 61 (leaf 5) (leaf 7)) (leaf 7))

def part4_4270 : Tree :=
  (ask 196 (ask 96 (leaf 5) (ask 61 (ask 6 (leaf 5) (leaf 3)) (leaf 7))) (ask 12 (ask 42 (leaf 5) (leaf 7)) (ask 49 (ask 84 (leaf 5) (leaf 7)) (ask 63 part4_3687 part4_4269))))

def part4_4271 : Tree :=
  (ask 126 (leaf 5) (ask 96 (leaf 5) (ask 26 (ask 6 (leaf 5) (leaf 3)) (leaf 7))))

def part4_4272 : Tree :=
  (ask 126 (ask 61 (leaf 5) (ask 26 (ask 11 (leaf 5) (leaf 2)) (leaf 7))) (ask 12 (ask 42 (leaf 5) (leaf 7)) (ask 49 (ask 84 (leaf 5) (leaf 7)) (ask 63 part4_3687 part4_4269))))

def part4_4273 : Tree :=
  (ask 63 (ask 98 (leaf 5) (leaf 7)) (ask 126 (ask 161 (leaf 5) (leaf 7)) (leaf 7)))

def part4_4274 : Tree :=
  (ask 16 (ask 126 (ask 30 (ask 65 (leaf 7) (leaf 5)) (leaf 5)) (ask 161 (ask 30 (leaf 7) part4_211) (leaf 7))) (ask 35 (ask 77 (leaf 3) (ask 98 (leaf 3) (leaf 7))) (ask 2 (ask 77 part4_1443 (leaf 7)) (ask 49 part4_3609 part4_4273))))

def part4_4275 : Tree :=
  (ask 89 (ask 4 (leaf 5) (leaf 3)) (leaf 7))

def part4_4276 : Tree :=
  (ask 63 (ask 168 (leaf 5) (leaf 7)) (leaf 7))

def part4_4277 : Tree :=
  (ask 161 (ask 31 (leaf 5) (leaf 7)) (leaf 7))

def part4_4278 : Tree :=
  (ask 3 (ask 63 (ask 133 (leaf 5) (leaf 7)) (leaf 7)) (ask 17 (ask 42 (ask 77 (leaf 5) (leaf 7)) (leaf 7)) (ask 84 (ask 119 part4_3602 (leaf 7)) (ask 126 part4_4277 (leaf 7)))))

def part4_4279 : Tree :=
  (ask 12 (ask 112 (ask 42 (leaf 5) (ask 77 (leaf 5) (leaf 7))) (ask 33 (ask 63 part4_59 (leaf 7)) (ask 42 part4_3666 part4_3936))) (ask 98 (ask 133 (ask 63 (leaf 5) part4_3703) (ask 119 part4_4275 part4_4276)) (ask 49 (ask 84 part4_3937 part4_3539) (ask 10 (leaf 7) part4_4278))))

def part4_4280 : Tree :=
  (ask 63 (ask 10 (leaf 7) (ask 45 (leaf 7) (ask 150 (leaf 7) (leaf 5)))) (leaf 7))

def part4_4281 : Tree :=
  (ask 154 (ask 29 (leaf 5) (leaf 3)) (leaf 7))

def part4_4282 : Tree :=
  (ask 63 (ask 133 (leaf 5) (leaf 7)) (ask 91 (ask 126 (leaf 5) (leaf 7)) (leaf 7)))

def part4_4283 : Tree :=
  (ask 185 (ask 63 (ask 10 (leaf 7) (ask 150 (leaf 7) part4_622)) (leaf 7)) (ask 98 (ask 63 (leaf 5) (ask 133 (leaf 5) (leaf 7))) (ask 12 (ask 42 part4_391 (leaf 7)) (ask 49 part4_4281 part4_4282))))

def part4_4284 : Tree :=
  (ask 63 (ask 168 (leaf 5) (leaf 7)) (ask 91 (ask 126 (leaf 5) (leaf 7)) (leaf 7)))

def part4_4285 : Tree :=
  (ask 133 (ask 63 (leaf 5) (ask 168 (leaf 5) (ask 203 (leaf 5) (leaf 7)))) (ask 203 (ask 63 (leaf 5) (ask 168 (leaf 5) (leaf 7))) (ask 12 (ask 42 part4_1443 (leaf 7)) (ask 49 part4_3609 part4_4284))))

def part4_4286 : Tree :=
  (ask 160 (leaf 7) (ask 16 (leaf 5) (leaf 3)))

def part4_4287 : Tree :=
  (ask 25 (ask 60 (leaf 7) (leaf 5)) (leaf 5))

def part4_4288 : Tree :=
  (ask 126 (ask 95 (leaf 7) (ask 26 (leaf 5) (leaf 3))) (leaf 7))

def part4_4289 : Tree :=
  (ask 42 (leaf 3) (ask 63 (leaf 3) (leaf 7)))

def part4_4290 : Tree :=
  (ask 12 (ask 42 (ask 2 (leaf 5) (leaf 3)) (leaf 7)) (ask 4 (ask 49 (leaf 5) (leaf 7)) (ask 63 (ask 133 (leaf 5) (leaf 7)) (ask 91 part4_3651 (leaf 7)))))

def part4_4291 : Tree :=
  (ask 42 (ask 2 (leaf 5) (leaf 3)) (leaf 7))

def part4_4292 : Tree :=
  (ask 49 (ask 84 (leaf 5) (leaf 7)) (ask 63 (ask 133 (leaf 5) (leaf 7)) (leaf 7)))

def part4_4293 : Tree :=
  (ask 133 (leaf 5) (ask 168 (leaf 5) (leaf 7)))

def part4_4294 : Tree :=
  (ask 49 (ask 84 (leaf 5) (leaf 7)) (ask 133 (ask 168 (leaf 5) (leaf 7)) (leaf 7)))

def part4_4295 : Tree :=
  (ask 49 (ask 84 (leaf 5) (ask 119 (leaf 5) (leaf 7))) (ask 84 (ask 119 (leaf 5) (leaf 7)) (leaf 7)))

def part4_4296 : Tree :=
  (ask 63 (ask 133 (ask 168 (leaf 5) (leaf 7)) (leaf 7)) (leaf 7))

def part4_4297 : Tree :=
  (ask 10 (leaf 7) (ask 17 (ask 42 (ask 77 (leaf 5) (leaf 7)) (leaf 7)) (ask 24 (ask 49 part4_3609 (leaf 7)) (ask 41 part4_4165 part4_4296))))

def part4_4298 : Tree :=
  (ask 6 (ask 20 (ask 126 (ask 55 (leaf 7) part4_4286) (leaf 7)) (ask 11 (ask 161 part4_4287 part4_4288) (ask 105 part4_4289 part4_4290))) (ask 12 (ask 77 (ask 42 (leaf 5) part4_3652) (ask 27 part4_4291 part4_4292)) (ask 13 (ask 63 part4_4293 part4_4294) (ask 19 part4_4295 part4_4297))))

def part4_4299 : Tree :=
  (ask 49 (ask 154 (leaf 5) (leaf 7)) (leaf 7))

def part4_4300 : Tree :=
  (ask 119 (ask 49 (leaf 5) (ask 154 (leaf 5) (ask 189 (leaf 5) (leaf 7)))) (ask 189 (ask 49 (leaf 5) (ask 154 (leaf 5) (leaf 7))) (ask 31 (ask 91 part4_314 (leaf 7)) (ask 42 part4_3666 part4_4299))))

def part4_4301 : Tree :=
  (ask 90 (leaf 7) (ask 36 (leaf 5) (leaf 3)))

def part4_4302 : Tree :=
  (ask 49 (ask 9 (leaf 5) (leaf 3)) (leaf 7))

def part4_4303 : Tree :=
  (ask 42 (ask 77 (leaf 5) (leaf 7)) (ask 91 (ask 126 (leaf 5) (leaf 7)) (leaf 7)))

def part4_4304 : Tree :=
  (ask 154 (leaf 5) (ask 189 (leaf 5) (leaf 7)))

def part4_4305 : Tree :=
  (ask 8 (ask 63 (ask 98 (leaf 5) (leaf 7)) (leaf 7)) (ask 22 (ask 42 (ask 77 (leaf 5) (leaf 7)) (leaf 7)) (ask 91 (ask 126 part4_3731 (leaf 7)) (ask 119 part4_3653 (leaf 7)))))

def part4_4306 : Tree :=
  (ask 31 (ask 6 (ask 126 (ask 20 part4_684 (leaf 5)) (ask 91 part4_4301 (leaf 7))) (ask 70 (ask 49 (leaf 3) part4_3702) (ask 34 part4_4302 part4_4303))) (ask 52 (ask 42 (ask 77 (leaf 5) part4_3652) (ask 94 part4_4302 part4_3707)) (ask 49 (ask 119 part4_4304 part4_3653) (ask 15 (leaf 7) part4_4305))))

def part4_4307 : Tree :=
  (ask 147 (leaf 5) (ask 182 (leaf 5) (leaf 7)))

def part4_4308 : Tree :=
  (ask 24 (ask 49 (ask 84 (leaf 5) (leaf 7)) (leaf 7)) (ask 31 (ask 91 (ask 126 (leaf 5) (leaf 7)) (leaf 7)) (ask 63 (ask 98 part4_3562 (leaf 7)) (ask 112 part4_3949 (leaf 7)))))

def part4_4309 : Tree :=
  (ask 42 (ask 77 (ask 112 (leaf 5) (ask 147 (leaf 5) part4_3728)) (ask 112 (ask 147 (leaf 5) part4_3728) (ask 91 part4_3651 part4_3949))) (ask 26 (ask 126 (ask 91 (leaf 5) part4_3731) (ask 47 part4_3690 part4_3603)) (ask 77 (ask 112 part4_4307 part4_3949) (ask 10 (leaf 7) part4_4308))))

def part4_4310 : Tree :=
  (ask 196 (leaf 5) (ask 26 (leaf 5) (leaf 7)))

def part4_4311 : Tree :=
  (ask 196 (ask 26 (leaf 5) (leaf 7)) (leaf 7))

def part4_4312 : Tree :=
  (ask 91 (leaf 5) (ask 126 (leaf 5) (leaf 7)))

def part4_4313 : Tree :=
  (ask 91 (ask 196 (ask 11 (leaf 5) (leaf 3)) (leaf 7)) (leaf 7))

def part4_4314 : Tree :=
  (ask 24 (ask 49 (leaf 5) (leaf 7)) (ask 63 (ask 98 (leaf 5) (leaf 7)) (ask 91 (ask 126 (leaf 5) (leaf 7)) (leaf 7))))

def part4_4315 : Tree :=
  (ask 20 (leaf 7) (ask 25 (leaf 7) (ask 30 (leaf 7) (ask 12 part4_2558 part4_4314))))

def part4_4316 : Tree :=
  (ask 42 (leaf 5) (ask 112 (leaf 5) (leaf 7)))

def part4_4317 : Tree :=
  (ask 42 (ask 147 (ask 2 (leaf 5) (leaf 3)) (leaf 7)) (leaf 7))

def part4_4318 : Tree :=
  (ask 42 (ask 77 (leaf 5) (leaf 7)) (ask 49 (ask 84 (leaf 5) (leaf 7)) (ask 63 (ask 98 (leaf 5) (leaf 7)) (leaf 7))))

def part4_4319 : Tree :=
  (ask 20 (leaf 7) (ask 25 (leaf 7) (ask 30 (leaf 7) (ask 26 part4_3553 part4_4318))))

def part4_4320 : Tree :=
  (ask 49 (ask 84 (ask 119 (leaf 5) (leaf 7)) (leaf 7)) (ask 63 (ask 98 (ask 133 (leaf 5) (leaf 7)) (leaf 7)) (ask 91 (ask 126 part4_3731 (leaf 7)) (leaf 7))))

def part4_4321 : Tree :=
  (ask 91 (ask 126 (ask 66 (leaf 5) (ask 101 (leaf 5) (leaf 7))) (ask 161 (ask 196 (leaf 5) (leaf 7)) (leaf 7))) (ask 33 (ask 63 (ask 98 (leaf 5) (leaf 7)) (leaf 7)) (ask 126 (ask 161 part4_3700 (leaf 7)) (leaf 7))))

def part4_4322 : Tree :=
  (ask 10 (leaf 5) (leaf 7))

def part4_4323 : Tree :=
  (ask 30 (leaf 7) (leaf 5))

def part4_4324 : Tree :=
  (ask 2 (ask 42 (ask 77 (ask 112 part4_4323 (leaf 7)) (leaf 7)) (leaf 7)) (ask 4 (ask 49 (ask 84 part4_2525 (leaf 7)) (leaf 7)) (ask 91 (ask 126 part4_3731 (leaf 7)) (ask 98 part4_3611 (leaf 7)))))

def part4_4325 : Tree :=
  (ask 63 (ask 98 (ask 33 (ask 38 (leaf 5) part4_2327) (ask 68 part4_3967 (leaf 7))) (ask 133 (ask 168 part4_3524 (leaf 7)) (leaf 7))) (ask 35 (ask 70 (ask 105 part4_4322 (leaf 7)) (leaf 7)) (ask 15 (leaf 7) (ask 20 (leaf 7) part4_4324))))

def part4_4326 : Tree :=
  (ask 31 (ask 161 (ask 91 (ask 126 (leaf 5) part4_4310) (ask 126 part4_4310 part4_4311)) (ask 136 (ask 26 part4_4312 part4_4313) (ask 15 (leaf 7) part4_4315))) (ask 12 (ask 117 (ask 77 part4_4316 part4_4317) (ask 15 (leaf 7) part4_4319)) (ask 24 (ask 59 part4_4295 part4_4320) (ask 26 part4_4321 part4_4325))))

def part4_4327 : Tree :=
  (ask 56 (ask 91 (ask 126 (ask 161 (leaf 5) part4_4267) (ask 161 part4_4268 part4_4270)) (ask 196 (ask 161 part4_4271 part4_4272) (ask 26 part4_4274 part4_4279))) (ask 3 (ask 115 (ask 80 part4_4280 part4_4283) (ask 98 part4_4285 part4_4298)) (ask 19 (ask 84 part4_4300 part4_4306) (ask 17 part4_4309 part4_4326))))

def part4_4328 : Tree :=
  (ask 51 (leaf 7) (ask 86 (leaf 7) (ask 156 (leaf 7) (ask 42 (leaf 5) part4_3892))))

def part4_4329 : Tree :=
  (ask 42 (ask 9 (leaf 7) (ask 149 (leaf 7) (ask 23 (leaf 7) part4_4064))) (leaf 7))

def part4_4330 : Tree :=
  (ask 35 (ask 70 (leaf 5) (leaf 7)) (ask 56 (ask 91 (leaf 5) (leaf 7)) (leaf 7)))

def part4_4331 : Tree :=
  (ask 9 (ask 42 (ask 16 (leaf 7) (ask 58 (leaf 7) part4_1443)) (leaf 7)) (ask 112 (ask 42 (leaf 5) (ask 77 (leaf 5) (leaf 7))) (ask 8 (ask 98 part4_59 (leaf 7)) (ask 12 part4_2558 part4_4330))))

def part4_4332 : Tree :=
  (ask 9 (leaf 7) (leaf 5))

def part4_4333 : Tree :=
  (ask 42 (ask 79 (leaf 7) (ask 163 (leaf 7) (ask 37 part4_4332 part4_409))) (leaf 7))

def part4_4334 : Tree :=
  (ask 31 (leaf 7) (ask 27 (leaf 5) (leaf 2)))

def part4_4335 : Tree :=
  (ask 70 (leaf 2) (leaf 7))

def part4_4336 : Tree :=
  (ask 98 (ask 3 (leaf 5) (leaf 2)) (leaf 7))

def part4_4337 : Tree :=
  (ask 10 (ask 35 (leaf 5) (leaf 7)) (ask 12 (ask 42 (leaf 5) (leaf 7)) (ask 49 (ask 84 (leaf 5) (leaf 7)) (leaf 7))))

def part4_4338 : Tree :=
  (ask 191 (ask 182 (ask 79 (leaf 7) (ask 37 part4_4332 part4_411)) (leaf 7)) (ask 17 (ask 77 (ask 31 part4_330 (leaf 5)) (ask 42 part4_4334 (leaf 7))) (ask 56 (ask 42 (leaf 2) part4_4335) (ask 8 part4_4336 part4_4337))))

def part4_4339 : Tree :=
  (ask 35 (ask 70 (leaf 5) (leaf 7)) (ask 49 (ask 84 (leaf 5) (leaf 7)) (leaf 7)))

def part4_4340 : Tree :=
  (ask 77 (ask 22 (leaf 5) (ask 127 (leaf 5) (ask 92 part4_633 (leaf 7)))) (ask 147 (ask 22 (leaf 5) (ask 42 part4_633 (leaf 7))) (ask 8 (ask 98 part4_4076 (leaf 7)) (ask 12 part4_2558 part4_4339))))

def part4_4341 : Tree :=
  (ask 10 (leaf 7) (ask 13 (leaf 5) (leaf 3)))

def part4_4342 : Tree :=
  (ask 63 (ask 13 (leaf 5) (leaf 3)) (ask 35 (leaf 3) (leaf 7)))

def part4_4343 : Tree :=
  (ask 12 (ask 42 (ask 22 (leaf 5) (leaf 3)) (leaf 7)) (ask 35 (ask 70 (leaf 5) (leaf 7)) (ask 49 (ask 84 (leaf 5) (leaf 7)) (ask 63 part4_3687 (leaf 7)))))

def part4_4344 : Tree :=
  (ask 51 (ask 86 (leaf 7) (leaf 5)) (leaf 5))

def part4_4345 : Tree :=
  (ask 77 (ask 58 (leaf 7) (ask 22 (leaf 5) (leaf 3))) (leaf 7))

def part4_4346 : Tree :=
  (ask 35 (leaf 3) (ask 77 (leaf 3) (leaf 7)))

def part4_4347 : Tree :=
  (ask 29 (ask 119 (ask 4 (leaf 5) (leaf 3)) (leaf 7)) (ask 12 (ask 42 (leaf 5) (leaf 7)) (ask 35 (ask 70 (leaf 5) (leaf 7)) (leaf 7))))

def part4_4348 : Tree :=
  (ask 35 (leaf 5) (ask 105 (leaf 5) (leaf 7)))

def part4_4349 : Tree :=
  (ask 54 (ask 84 (ask 4 (leaf 5) (leaf 3)) (leaf 7)) (ask 35 (ask 105 (leaf 5) (leaf 7)) (leaf 7)))

def part4_4350 : Tree :=
  (ask 49 (ask 84 (leaf 5) (ask 119 (leaf 5) (leaf 7))) (ask 119 (ask 29 (ask 4 (leaf 5) (leaf 3)) (leaf 7)) (leaf 7)))

def part4_4351 : Tree :=
  (ask 6 (leaf 7) (ask 11 (leaf 7) (ask 51 (leaf 7) (ask 8 part4_3557 part4_4337))))

def part4_4352 : Tree :=
  (ask 3 (ask 31 (ask 63 (ask 136 (leaf 7) part4_4341) (leaf 7)) (ask 8 (ask 133 (leaf 5) part4_4342) (ask 126 part4_4289 part4_4343))) (ask 17 (ask 37 (ask 42 part4_4344 part4_4345) (ask 56 part4_4346 part4_4347)) (ask 15 (ask 70 part4_4348 part4_4349) (ask 89 part4_4350 part4_4351))))

def part4_4353 : Tree :=
  (ask 77 (leaf 5) (ask 182 (leaf 5) (ask 12 (leaf 5) (ask 47 (leaf 5) (leaf 7)))))

def part4_4354 : Tree :=
  (ask 77 (ask 12 (leaf 5) (ask 117 (leaf 5) (ask 47 part4_3213 (leaf 7)))) (ask 182 (ask 12 (leaf 5) (ask 47 (leaf 5) (leaf 7))) (ask 8 (ask 63 (leaf 5) (leaf 7)) (ask 12 part4_3274 part4_3936))))

def part4_4355 : Tree :=
  (ask 77 (ask 22 (leaf 5) (ask 127 (leaf 5) (ask 92 part4_633 (leaf 7)))) (ask 182 (ask 12 (leaf 5) (ask 47 (leaf 5) (leaf 7))) (ask 12 (ask 57 part4_1443 (leaf 7)) (ask 8 part4_3557 part4_3936))))

def part4_4356 : Tree :=
  (ask 90 (leaf 7) (ask 3 (leaf 5) (leaf 3)))

def part4_4357 : Tree :=
  (ask 77 (ask 22 (leaf 5) (leaf 3)) (leaf 7))

def part4_4358 : Tree :=
  (ask 34 (ask 49 (leaf 5) (leaf 7)) (ask 63 (ask 98 (leaf 5) (leaf 7)) (leaf 7)))

def part4_4359 : Tree :=
  (ask 182 (ask 37 (leaf 5) (leaf 3)) (leaf 7))

def part4_4360 : Tree :=
  (ask 49 (ask 84 (leaf 5) (leaf 7)) (ask 56 (ask 91 (leaf 5) (leaf 7)) (ask 63 (ask 98 (leaf 5) (leaf 7)) (leaf 7))))

def part4_4361 : Tree :=
  (ask 20 (leaf 7) (ask 25 (leaf 7) (ask 65 (leaf 7) (ask 22 part4_3666 part4_4360))))

def part4_4362 : Tree :=
  (ask 8 (ask 13 (ask 63 (ask 20 part4_2659 (leaf 5)) (ask 98 part4_4356 (leaf 7))) (ask 35 (ask 56 (leaf 3) part4_3614) (ask 47 part4_4357 part4_4358))) (ask 47 (ask 22 (ask 77 (leaf 5) part4_3728) (ask 77 part4_4359 part4_3936)) (ask 19 (ask 49 part4_4172 part4_3693) (ask 10 (leaf 7) part4_4361))))

def part4_4363 : Tree :=
  (ask 115 (leaf 7) (ask 13 (leaf 5) (leaf 3)))

def part4_4364 : Tree :=
  (ask 98 (ask 60 (leaf 7) (ask 33 (leaf 5) (leaf 3))) (leaf 7))

def part4_4365 : Tree :=
  (ask 56 (leaf 3) (ask 77 (leaf 3) (leaf 7)))

def part4_4366 : Tree :=
  (ask 32 (ask 77 (ask 12 (leaf 5) (leaf 3)) (leaf 7)) (ask 19 (ask 49 (leaf 5) (leaf 7)) (ask 98 (ask 133 (leaf 5) (leaf 7)) (leaf 7))))

def part4_4367 : Tree :=
  (ask 63 (ask 133 (ask 10 (ask 31 part4_501 (leaf 5)) (leaf 5)) (ask 168 (ask 10 part4_896 (leaf 5)) (ask 98 part4_4341 (leaf 7)))) (ask 45 (ask 98 (ask 10 (leaf 7) part4_4363) (leaf 7)) (ask 18 (ask 168 part4_4287 part4_4364) (ask 35 part4_4365 part4_4366))))

def part4_4368 : Tree :=
  (ask 161 (ask 6 (leaf 5) (leaf 3)) (ask 42 (leaf 2) (leaf 7)))

def part4_4369 : Tree :=
  (ask 6 (ask 20 (leaf 7) (leaf 5)) (leaf 5))

def part4_4370 : Tree :=
  (ask 77 (ask 6 (leaf 7) (ask 12 (leaf 5) (leaf 3))) (leaf 7))

def part4_4371 : Tree :=
  (ask 77 (leaf 3) (ask 98 (leaf 3) (leaf 7)))

def part4_4372 : Tree :=
  (ask 47 (ask 77 (ask 12 (leaf 5) (leaf 3)) (leaf 7)) (ask 13 (ask 63 (leaf 5) (leaf 7)) (ask 49 (ask 84 (leaf 5) (leaf 7)) (leaf 7))))

def part4_4373 : Tree :=
  (ask 98 (leaf 5) (ask 133 (leaf 5) (leaf 7)))

def part4_4374 : Tree :=
  (ask 98 (ask 203 (ask 18 (leaf 5) (leaf 3)) (leaf 7)) (ask 49 (ask 84 (leaf 5) (leaf 7)) (leaf 7)))

def part4_4375 : Tree :=
  (ask 24 (ask 49 (ask 84 (leaf 5) (leaf 7)) (leaf 7)) (ask 42 (ask 77 (ask 112 (leaf 5) (leaf 7)) (leaf 7)) (ask 63 (ask 98 part4_3562 (leaf 7)) (leaf 7))))

def part4_4376 : Tree :=
  (ask 56 (ask 35 (ask 77 (leaf 3) (ask 98 (leaf 3) part4_3536)) (ask 185 (ask 77 (leaf 3) part4_3683) (ask 26 part4_4368 part4_4318))) (ask 17 (ask 27 (ask 42 part4_4369 part4_4370) (ask 35 part4_4371 part4_4372)) (ask 68 (ask 63 part4_4373 part4_4374) (ask 19 part4_4295 part4_4375))))

def part4_4377 : Tree :=
  (ask 77 (ask 12 (leaf 5) (leaf 3)) (ask 49 (leaf 5) (leaf 7)))

def part4_4378 : Tree :=
  (ask 49 (leaf 5) (ask 119 (leaf 5) (leaf 7)))

def part4_4379 : Tree :=
  (ask 119 (ask 134 (ask 9 (leaf 5) (leaf 3)) (leaf 7)) (leaf 7))

def part4_4380 : Tree :=
  (ask 112 (leaf 5) (ask 182 (leaf 5) (leaf 7)))

def part4_4381 : Tree :=
  (ask 182 (ask 92 (ask 12 (leaf 5) (leaf 3)) (leaf 7)) (leaf 7))

def part4_4382 : Tree :=
  (ask 3 (ask 63 (ask 98 (leaf 5) (leaf 7)) (leaf 7)) (ask 17 (ask 112 (ask 182 (leaf 5) (leaf 7)) (leaf 7)) (ask 49 (ask 84 part4_3563 (leaf 7)) (ask 56 part4_4165 (leaf 7)))))

def part4_4383 : Tree :=
  (ask 42 (ask 112 (ask 77 (leaf 5) (ask 182 (leaf 5) part4_3274)) (ask 22 (ask 77 (leaf 5) part4_3728) (ask 77 part4_4359 part4_3936))) (ask 29 (ask 92 (ask 35 (leaf 3) part4_4377) (ask 84 part4_4378 part4_4379)) (ask 77 (ask 57 part4_4380 part4_4381) (ask 10 (leaf 7) part4_4382))))

def part4_4384 : Tree :=
  (ask 49 (ask 154 (ask 9 (leaf 5) (leaf 3)) (leaf 7)) (leaf 7))

def part4_4385 : Tree :=
  (ask 29 (ask 49 (leaf 5) (leaf 7)) (ask 56 (ask 91 (leaf 5) (leaf 7)) (ask 63 (ask 98 (leaf 5) (leaf 7)) (leaf 7))))

def part4_4386 : Tree :=
  (ask 20 (leaf 7) (ask 25 (leaf 7) (ask 65 (leaf 7) (ask 12 part4_2558 part4_4385))))

def part4_4387 : Tree :=
  (ask 119 (ask 89 (ask 4 (leaf 5) (leaf 3)) (leaf 7)) (leaf 7))

def part4_4388 : Tree :=
  (ask 20 (leaf 7) (ask 25 (leaf 7) (ask 65 (leaf 7) (ask 22 part4_2558 part4_4360))))

def part4_4389 : Tree :=
  (ask 42 (ask 77 (leaf 5) (ask 112 (leaf 5) (leaf 7))) (ask 77 (ask 112 (leaf 5) (leaf 7)) (leaf 7)))

def part4_4390 : Tree :=
  (ask 42 (ask 77 (ask 112 (leaf 5) (leaf 7)) (leaf 7)) (ask 56 (ask 91 (ask 126 (leaf 5) (leaf 7)) (leaf 7)) (ask 63 (ask 98 part4_3562 (leaf 7)) (leaf 7))))

def part4_4391 : Tree :=
  (ask 56 (ask 91 (ask 26 (leaf 5) (ask 61 (leaf 5) (leaf 7))) (ask 126 (ask 161 (leaf 5) (leaf 7)) (leaf 7))) (ask 43 (ask 63 (ask 98 (leaf 5) (leaf 7)) (leaf 7)) (ask 91 (ask 126 part4_3731 (leaf 7)) (leaf 7))))

def part4_4392 : Tree :=
  (ask 4 (ask 49 (ask 84 (ask 119 part4_2469 (leaf 7)) (leaf 7)) (leaf 7)) (ask 16 (ask 56 (ask 91 part4_49 (leaf 7)) (leaf 7)) (ask 42 (ask 77 part4_3652 (leaf 7)) (ask 98 part4_3611 (leaf 7)))))

def part4_4393 : Tree :=
  (ask 63 (ask 98 (ask 33 (ask 43 (leaf 5) part4_4002) (ask 68 part4_3287 (leaf 7))) (ask 133 (ask 168 part4_3524 (leaf 7)) (leaf 7))) (ask 35 (ask 70 (ask 105 part4_2178 (leaf 7)) (leaf 7)) (ask 10 (leaf 7) (ask 20 (leaf 7) part4_4392))))

def part4_4394 : Tree :=
  (ask 19 (ask 84 (ask 49 (ask 119 (leaf 5) part4_4304) (ask 119 part4_4304 part4_3653)) (ask 124 (ask 189 part4_4378 part4_4384) (ask 10 (leaf 7) part4_4386))) (ask 29 (ask 134 (ask 49 part4_4172 part4_4387) (ask 10 (leaf 7) part4_4388)) (ask 12 (ask 82 part4_4389 part4_4390) (ask 36 part4_4391 part4_4393))))

def part4_4395 : Tree :=
  (ask 30 (ask 121 (ask 79 (ask 16 (leaf 7) part4_4328) (ask 184 part4_4329 part4_4331)) (ask 16 (ask 51 part4_4333 part4_4338) (ask 112 part4_4340 part4_4352))) (ask 147 (ask 112 (ask 42 part4_4353 part4_4354) (ask 42 part4_4355 part4_4362)) (ask 8 (ask 3 part4_4367 part4_4376) (ask 47 part4_4383 part4_4394))))

def part4_4396 : Tree :=
  (ask 84 (leaf 5) (ask 189 (leaf 5) (ask 19 (leaf 5) (ask 54 (leaf 5) (leaf 7)))))

def part4_4397 : Tree :=
  (ask 84 (ask 19 (leaf 5) (ask 124 (leaf 5) (ask 54 part4_360 (leaf 7)))) (ask 189 (ask 19 (leaf 5) (ask 54 (leaf 5) (leaf 7))) (ask 8 (ask 63 (leaf 5) (leaf 7)) (ask 29 part4_2799 (leaf 7)))))

def part4_4398 : Tree :=
  (ask 84 (ask 29 (leaf 5) (ask 134 (leaf 5) (ask 99 part4_419 (leaf 7)))) (ask 189 (ask 19 (leaf 5) (ask 54 (leaf 5) (leaf 7))) (ask 19 (ask 64 part4_1088 (leaf 7)) (ask 63 part4_3687 (leaf 7)))))

def part4_4399 : Tree :=
  (ask 168 (ask 8 (leaf 5) (leaf 3)) (leaf 7))

def part4_4400 : Tree :=
  (ask 189 (ask 29 (leaf 5) (leaf 3)) (leaf 7))

def part4_4401 : Tree :=
  (ask 35 (ask 70 (leaf 5) (leaf 7)) (ask 56 (ask 91 (leaf 5) (leaf 7)) (ask 84 (ask 189 (leaf 5) (leaf 7)) (leaf 7))))

def part4_4402 : Tree :=
  (ask 13 (leaf 7) (ask 18 (leaf 7) (ask 23 (leaf 7) (ask 12 part4_2558 part4_4401))))

def part4_4403 : Tree :=
  (ask 33 (ask 99 (ask 42 (leaf 3) (ask 63 part4_286 part4_3609)) (ask 98 (ask 63 (leaf 5) part4_3562) (ask 63 part4_4399 (leaf 7)))) (ask 99 (ask 89 (ask 84 (leaf 5) part4_3623) (ask 84 part4_4400 (leaf 7))) (ask 8 (ask 63 part4_3687 (leaf 7)) (ask 3 (leaf 7) part4_4402))))

def part4_4404 : Tree :=
  (ask 19 (leaf 5) (leaf 3))

def part4_4405 : Tree :=
  (ask 63 (ask 13 (leaf 5) (leaf 3)) (ask 119 (leaf 5) (leaf 7)))

def part4_4406 : Tree :=
  (ask 168 (ask 8 (leaf 5) (leaf 3)) (ask 35 (leaf 2) (leaf 7)))

def part4_4407 : Tree :=
  (ask 42 (ask 105 (leaf 3) (ask 126 (leaf 3) (ask 63 part4_59 part4_3892))) (ask 84 (ask 49 (ask 4 (leaf 5) part4_4404) (ask 147 (leaf 3) part4_4405)) (ask 98 (ask 63 (leaf 5) part4_3562) (ask 63 part4_4406 part4_4218))))

def part4_4408 : Tree :=
  (ask 168 (ask 34 (leaf 7) (ask 58 (leaf 5) (leaf 3))) (leaf 7))

def part4_4409 : Tree :=
  (ask 84 (leaf 3) (ask 105 (leaf 3) (leaf 7)))

def part4_4410 : Tree :=
  (ask 168 (ask 78 (ask 43 (leaf 5) (leaf 3)) (leaf 7)) (leaf 7))

def part4_4411 : Tree :=
  (ask 120 (ask 10 (leaf 5) (leaf 3)) (leaf 7))

def part4_4412 : Tree :=
  (ask 3 (ask 98 (ask 168 (leaf 5) (leaf 7)) (leaf 7)) (ask 17 (ask 42 (ask 77 (leaf 5) (leaf 7)) (leaf 7)) (ask 49 (ask 84 part4_3563 (leaf 7)) (ask 56 part4_4165 (leaf 7)))))

def part4_4413 : Tree :=
  (ask 133 (ask 98 (ask 63 (leaf 5) (ask 168 (leaf 5) part4_3647)) (ask 203 (ask 63 (leaf 5) part4_3703) (ask 63 part4_4399 (leaf 7)))) (ask 63 (ask 13 (ask 43 part4_4369 part4_4408) (ask 42 part4_4409 part4_4410)) (ask 15 (ask 105 part4_4411 (leaf 7)) (ask 10 (leaf 7) part4_4412))))

def part4_4414 : Tree :=
  (ask 11 (ask 18 (leaf 7) (leaf 5)) (leaf 5))

def part4_4415 : Tree :=
  (ask 189 (ask 25 (leaf 7) (ask 34 (leaf 5) (leaf 3))) (leaf 7))

def part4_4416 : Tree :=
  (ask 63 (leaf 3) (ask 105 (leaf 3) (leaf 7)))

def part4_4417 : Tree :=
  (ask 189 (ask 54 (ask 19 (leaf 5) (leaf 3)) (leaf 7)) (leaf 7))

def part4_4418 : Tree :=
  (ask 147 (ask 22 (leaf 5) (leaf 3)) (leaf 7))

def part4_4419 : Tree :=
  (ask 189 (ask 19 (leaf 5) (leaf 7)) (leaf 7))

def part4_4420 : Tree :=
  (ask 3 (ask 63 (ask 98 (leaf 5) (leaf 7)) (leaf 7)) (ask 10 (ask 35 (ask 70 (leaf 5) (leaf 7)) (leaf 7)) (ask 56 (ask 91 part4_3651 (leaf 7)) (ask 119 part4_4419 (leaf 7)))))

def part4_4421 : Tree :=
  (ask 49 (ask 119 (ask 84 (leaf 5) (ask 189 (leaf 5) part4_2799)) (ask 89 (ask 84 (leaf 5) part4_3623) (ask 84 part4_4400 (leaf 7)))) (ask 84 (ask 4 (ask 19 part4_4414 part4_4415) (ask 42 part4_4416 part4_4417)) (ask 12 (ask 42 part4_4418 (leaf 7)) (ask 17 (leaf 7) part4_4420))))

def part4_4422 : Tree :=
  (ask 27 (leaf 7) (ask 32 (leaf 7) (ask 37 (leaf 7) (ask 15 part4_3953 part4_4360))))

def part4_4423 : Tree :=
  (ask 42 (ask 147 (ask 17 (leaf 5) (leaf 3)) (leaf 7)) (leaf 7))

def part4_4424 : Tree :=
  (ask 13 (leaf 7) (ask 18 (leaf 7) (ask 23 (leaf 7) (ask 19 part4_3892 part4_4052))))

def part4_4425 : Tree :=
  (ask 35 (ask 70 (leaf 5) (ask 105 (leaf 5) (leaf 7))) (ask 70 (ask 105 (leaf 5) (leaf 7)) (leaf 7)))

def part4_4426 : Tree :=
  (ask 35 (ask 70 (ask 105 (leaf 5) (leaf 7)) (leaf 7)) (ask 49 (ask 84 (ask 119 (leaf 5) (leaf 7)) (leaf 7)) (ask 56 (ask 91 part4_3651 (leaf 7)) (leaf 7))))

def part4_4427 : Tree :=
  (ask 49 (ask 84 (ask 29 (leaf 5) (ask 64 (leaf 5) (leaf 7))) (ask 119 (ask 189 (leaf 5) (leaf 7)) (leaf 7))) (ask 26 (ask 56 (ask 91 (leaf 5) (leaf 7)) (leaf 7)) (ask 84 (ask 119 part4_3623 (leaf 7)) (leaf 7))))

def part4_4428 : Tree :=
  (ask 26 (leaf 5) (leaf 7))

def part4_4429 : Tree :=
  (ask 40 (leaf 5) (leaf 7))

def part4_4430 : Tree :=
  (ask 4 (ask 49 (ask 84 (ask 119 part4_2469 (leaf 7)) (leaf 7)) (leaf 7)) (ask 16 (ask 91 (ask 126 part4_83 (leaf 7)) (leaf 7)) (ask 42 (ask 77 part4_3652 (leaf 7)) (ask 63 part4_3696 (leaf 7)))))

def part4_4431 : Tree :=
  (ask 56 (ask 91 (ask 26 (ask 36 (leaf 5) part4_2212) (ask 61 part4_3290 (leaf 7))) (ask 126 (ask 161 part4_4428 (leaf 7)) (leaf 7))) (ask 35 (ask 70 (ask 105 part4_4429 (leaf 7)) (leaf 7)) (ask 10 (leaf 7) (ask 20 (leaf 7) part4_4430))))

def part4_4432 : Tree :=
  (ask 8 (ask 113 (ask 133 (ask 63 (leaf 5) part4_3687) (ask 98 part4_3712 (leaf 7))) (ask 12 (ask 42 part4_3666 (leaf 7)) (ask 17 (leaf 7) part4_4422))) (ask 12 (ask 117 (ask 77 part4_4316 part4_4423) (ask 3 (leaf 7) part4_4424)) (ask 15 (ask 50 part4_4425 part4_4426) (ask 19 part4_4427 part4_4431))))

def part4_4433 : Tree :=
  (ask 98 (ask 23 (leaf 5) (ask 58 (leaf 5) (ask 93 (leaf 5) part4_1445))) (ask 168 (ask 203 (leaf 5) (ask 23 (leaf 5) part4_1444)) (ask 203 (ask 23 (leaf 5) part4_1444) (ask 23 part4_3524 (leaf 7)))))

def part4_4434 : Tree :=
  (ask 23 (leaf 5) (leaf 7))

def part4_4435 : Tree :=
  (ask 93 (ask 13 (leaf 5) (leaf 3)) (leaf 7))

def part4_4436 : Tree :=
  (ask 161 (ask 16 (leaf 5) (leaf 3)) (leaf 7))

def part4_4437 : Tree :=
  (ask 42 (ask 77 (leaf 5) (leaf 7)) (ask 49 (ask 84 (leaf 5) (leaf 7)) (ask 98 (ask 168 (leaf 5) (leaf 7)) (leaf 7))))

def part4_4438 : Tree :=
  (ask 11 (leaf 7) (ask 31 (leaf 7) (ask 36 (leaf 7) (ask 35 part4_3880 part4_4437))))

def part4_4439 : Tree :=
  (ask 58 (ask 98 (ask 168 (leaf 5) (ask 203 (leaf 5) part4_4434)) (ask 168 (ask 203 (leaf 5) part4_4434) (ask 203 part4_4434 (leaf 7)))) (ask 33 (ask 163 (ask 98 (leaf 5) part4_3703) (ask 168 part4_4435 (leaf 7))) (ask 26 (ask 56 part4_4436 (leaf 7)) (ask 6 (leaf 7) part4_4438))))

def part4_4440 : Tree :=
  (ask 203 (ask 13 (leaf 5) (leaf 3)) (ask 42 (leaf 2) (leaf 7)))

def part4_4441 : Tree :=
  (ask 203 (ask 23 (ask 3 (leaf 5) (leaf 3)) (leaf 7)) (leaf 7))

def part4_4442 : Tree :=
  (ask 128 (ask 3 (leaf 5) (leaf 3)) (leaf 7))

def part4_4443 : Tree :=
  (ask 10 (ask 35 (ask 70 (leaf 5) (leaf 7)) (leaf 7)) (ask 17 (ask 42 (ask 77 (leaf 5) (leaf 7)) (leaf 7)) (ask 49 (ask 84 part4_3563 (leaf 7)) (ask 56 part4_4165 (leaf 7)))))

def part4_4444 : Tree :=
  (ask 133 (ask 168 (ask 98 (leaf 5) (ask 203 (leaf 5) part4_4434)) (ask 93 (ask 98 (leaf 5) part4_3647) (ask 98 part4_4111 (leaf 7)))) (ask 98 (ask 168 (ask 163 (leaf 5) part4_4440) (ask 35 part4_4365 part4_4441)) (ask 23 (ask 203 part4_4442 (leaf 7)) (ask 3 (leaf 7) part4_4443))))

def part4_4445 : Tree :=
  (ask 196 (ask 6 (leaf 5) (leaf 3)) (leaf 7))

def part4_4446 : Tree :=
  (ask 35 (ask 70 (leaf 5) (leaf 7)) (ask 49 (ask 84 (leaf 5) (leaf 7)) (ask 56 (ask 91 (leaf 5) (leaf 7)) (leaf 7))))

def part4_4447 : Tree :=
  (ask 22 (leaf 7) (ask 27 (leaf 7) (ask 32 (leaf 7) (ask 23 part4_3687 part4_4446))))

def part4_4448 : Tree :=
  (ask 77 (leaf 5) (ask 112 (leaf 5) (leaf 7)))

def part4_4449 : Tree :=
  (ask 77 (ask 182 (ask 12 (leaf 5) (leaf 3)) (leaf 7)) (leaf 7))

def part4_4450 : Tree :=
  (ask 35 (ask 70 (leaf 5) (leaf 7)) (ask 49 (ask 84 (leaf 5) (leaf 7)) (ask 98 (ask 133 (leaf 5) (leaf 7)) (leaf 7))))

def part4_4451 : Tree :=
  (ask 11 (leaf 7) (ask 31 (leaf 7) (ask 36 (leaf 7) (ask 12 part4_2558 part4_4450))))

def part4_4452 : Tree :=
  (ask 35 (ask 70 (ask 105 (leaf 5) (leaf 7)) (leaf 7)) (ask 49 (ask 84 (ask 119 (leaf 5) (leaf 7)) (leaf 7)) (ask 98 (ask 133 part4_3703 (leaf 7)) (leaf 7))))

def part4_4453 : Tree :=
  (ask 98 (ask 133 (ask 33 (leaf 5) (ask 103 (leaf 5) (leaf 7))) (ask 168 (ask 203 (leaf 5) (leaf 7)) (leaf 7))) (ask 30 (ask 35 (ask 70 (leaf 5) (leaf 7)) (leaf 7)) (ask 133 (ask 168 part4_3647 (leaf 7)) (leaf 7))))

def part4_4454 : Tree :=
  (ask 75 (leaf 5) (leaf 7))

def part4_4455 : Tree :=
  (ask 12 (leaf 5) (leaf 7))

def part4_4456 : Tree :=
  (ask 4 (ask 49 (ask 84 (ask 119 part4_2371 (leaf 7)) (leaf 7)) (leaf 7)) (ask 6 (ask 56 (ask 91 part4_1502 (leaf 7)) (leaf 7)) (ask 70 (ask 105 part4_3812 (leaf 7)) (ask 98 part4_3611 (leaf 7)))))

def part4_4457 : Tree :=
  (ask 35 (ask 70 (ask 30 (ask 40 (leaf 5) part4_4454) (ask 65 part4_4429 (leaf 7))) (ask 105 (ask 140 part4_1165 (leaf 7)) (leaf 7))) (ask 42 (ask 77 (ask 112 part4_4455 (leaf 7)) (leaf 7)) (ask 17 (leaf 7) (ask 22 (leaf 7) part4_4456))))

def part4_4458 : Tree :=
  (ask 16 (ask 121 (ask 126 (ask 56 (leaf 5) part4_3553) (ask 91 part4_4445 (leaf 7))) (ask 12 (ask 42 part4_3666 (leaf 7)) (ask 17 (leaf 7) part4_4447))) (ask 47 (ask 152 (ask 42 part4_4448 part4_4449) (ask 6 (leaf 7) part4_4451)) (ask 19 (ask 54 part4_4295 part4_4452) (ask 23 part4_4453 part4_4457))))

def part4_4459 : Tree :=
  (ask 3 (ask 10 (leaf 7) (leaf 5)) (leaf 5))

def part4_4460 : Tree :=
  (ask 42 (ask 38 (leaf 7) (ask 32 (leaf 5) (leaf 3))) (leaf 7))

def part4_4461 : Tree :=
  (ask 42 (leaf 3) (ask 84 (leaf 3) (leaf 7)))

def part4_4462 : Tree :=
  (ask 42 (ask 147 (ask 32 (leaf 5) (leaf 3)) (leaf 7)) (leaf 7))

def part4_4463 : Tree :=
  (ask 30 (ask 20 (leaf 5) (leaf 3)) (leaf 7))

def part4_4464 : Tree :=
  (ask 42 (ask 112 (leaf 5) (leaf 7)) (ask 49 (ask 84 (leaf 5) (leaf 7)) (ask 63 (ask 98 (leaf 5) (leaf 7)) (leaf 7))))

def part4_4465 : Tree :=
  (ask 20 (leaf 7) (ask 25 (leaf 7) (ask 40 (leaf 7) (ask 16 part4_4117 part4_4464))))

def part4_4466 : Tree :=
  (ask 77 (ask 112 (ask 42 (leaf 5) (ask 147 (leaf 5) part4_3728)) (ask 37 (ask 42 (leaf 5) part4_3866) (ask 42 part4_4418 (leaf 7)))) (ask 162 (ask 17 (ask 182 part4_4459 part4_4460) (ask 63 part4_4461 part4_4462)) (ask 15 (ask 105 part4_4463 (leaf 7)) (ask 10 (leaf 7) part4_4465))))

def part4_4467 : Tree :=
  (ask 196 (ask 11 (leaf 5) (leaf 3)) (leaf 7))

def part4_4468 : Tree :=
  (ask 13 (leaf 7) (ask 18 (leaf 7) (ask 33 (leaf 7) (ask 35 part4_3880 part4_4122))))

def part4_4469 : Tree :=
  (ask 105 (ask 30 (ask 20 (leaf 5) (leaf 3)) (leaf 7)) (leaf 7))

def part4_4470 : Tree :=
  (ask 11 (leaf 7) (ask 26 (leaf 7) (ask 31 (leaf 7) (ask 35 part4_3880 part4_4318))))

def part4_4471 : Tree :=
  (ask 63 (ask 43 (leaf 5) (ask 78 (leaf 5) (leaf 7))) (ask 98 (ask 133 (leaf 5) (leaf 7)) (leaf 7)))

def part4_4472 : Tree :=
  (ask 42 (ask 22 (ask 77 (leaf 5) (leaf 7)) (leaf 7)) (ask 49 (ask 84 (ask 29 (leaf 5) (leaf 7)) (leaf 7)) (ask 63 (ask 98 part4_3562 (leaf 7)) (leaf 7))))

def part4_4473 : Tree :=
  (ask 22 (ask 37 (ask 77 (leaf 5) (ask 112 (leaf 5) (leaf 7))) (ask 72 (ask 77 (leaf 5) (leaf 7)) (leaf 7))) (ask 29 (ask 44 (ask 49 (leaf 5) (leaf 7)) (leaf 7)) (ask 92 (ask 127 part4_2370 (leaf 7)) (leaf 7))))

def part4_4474 : Tree :=
  (ask 4 (ask 84 (ask 119 (ask 154 part4_2469 (leaf 7)) (leaf 7)) (leaf 7)) (ask 26 (ask 56 (ask 91 part4_23 (leaf 7)) (leaf 7)) (ask 63 (ask 98 part4_3562 (leaf 7)) (ask 77 part4_3695 (leaf 7)))))

def part4_4475 : Tree :=
  (ask 49 (ask 84 (ask 29 (ask 44 (leaf 5) part4_2367) (ask 64 part4_2368 (leaf 7))) (ask 119 (ask 154 part4_3289 (leaf 7)) (leaf 7))) (ask 35 (ask 70 (ask 105 part4_1165 (leaf 7)) (leaf 7)) (ask 10 (leaf 7) (ask 20 (leaf 7) part4_4474))))

def part4_4476 : Tree :=
  (ask 16 (ask 121 (ask 56 (ask 91 (leaf 5) part4_3651) (ask 91 part4_4467 (leaf 7))) (ask 23 (ask 63 part4_3687 (leaf 7)) (ask 3 (leaf 7) part4_4468))) (ask 15 (ask 120 (ask 35 part4_3959 part4_4469) (ask 6 (leaf 7) part4_4470)) (ask 23 (ask 58 part4_4471 part4_4472) (ask 42 part4_4473 part4_4475))))

def part4_4477 : Tree :=
  (ask 91 (leaf 5) (ask 161 (leaf 5) (leaf 7)))

def part4_4478 : Tree :=
  (ask 91 (ask 196 (ask 6 (leaf 5) (leaf 3)) (leaf 7)) (leaf 7))

def part4_4479 : Tree :=
  (ask 126 (ask 32 (ask 4 (leaf 7) (leaf 5)) (leaf 5)) (ask 196 (ask 102 (leaf 7) (ask 6 (leaf 5) (leaf 3))) (leaf 7)))

def part4_4480 : Tree :=
  (ask 112 (ask 49 (leaf 3) (ask 70 (leaf 3) (leaf 7))) (ask 196 (ask 61 (ask 26 (leaf 5) (leaf 3)) (leaf 7)) (leaf 7)))

def part4_4481 : Tree :=
  (ask 49 (ask 154 (ask 29 (leaf 5) (leaf 3)) (leaf 7)) (leaf 7))

def part4_4482 : Tree :=
  (ask 15 (ask 35 (ask 70 (leaf 5) (leaf 7)) (leaf 7)) (ask 63 (ask 98 (ask 133 (leaf 5) (leaf 7)) (leaf 7)) (ask 126 (ask 161 part4_3700 (leaf 7)) (leaf 7))))

def part4_4483 : Tree :=
  (ask 49 (ask 154 (ask 24 (leaf 5) (leaf 3)) (leaf 7)) (leaf 7))

def part4_4484 : Tree :=
  (ask 26 (ask 56 (leaf 5) (leaf 7)) (ask 49 (ask 84 (leaf 5) (leaf 7)) (leaf 7)))

def part4_4485 : Tree :=
  (ask 27 (leaf 7) (ask 32 (leaf 7) (ask 15 (ask 35 (leaf 5) (leaf 7)) (ask 23 part4_3557 part4_4484))))

def part4_4486 : Tree :=
  (ask 70 (ask 25 (leaf 5) (leaf 7)) (leaf 7))

def part4_4487 : Tree :=
  (ask 4 (leaf 7) (ask 11 (ask 56 (ask 91 (leaf 5) (leaf 7)) (leaf 7)) (ask 18 (ask 63 part4_3687 (leaf 7)) (ask 35 part4_4486 (leaf 7)))))

def part4_4488 : Tree :=
  (ask 58 (ask 63 (ask 98 (leaf 5) (ask 133 (leaf 5) (leaf 7))) (ask 98 (ask 133 (leaf 5) (leaf 7)) (leaf 7))) (ask 51 (ask 56 (ask 91 (leaf 5) (leaf 7)) (leaf 7)) (ask 63 (ask 98 part4_3524 (leaf 7)) (leaf 7))))

def part4_4489 : Tree :=
  (ask 98 (ask 33 (leaf 5) (leaf 7)) (leaf 7))

def part4_4490 : Tree :=
  (ask 4 (ask 49 (ask 29 (ask 32 (leaf 7) part4_659) (leaf 7)) (leaf 7)) (ask 30 (ask 35 (ask 40 (leaf 5) (leaf 7)) (leaf 7)) (ask 56 (ask 36 part4_3720 (leaf 7)) (ask 63 part4_4489 (leaf 7)))))

def part4_4491 : Tree :=
  (ask 26 (ask 56 (ask 91 (ask 36 (leaf 5) part4_2212) (ask 126 part4_3731 (leaf 7))) (ask 91 (ask 126 part4_3731 (leaf 7)) (leaf 7))) (ask 22 (ask 42 (ask 47 part4_3666 (leaf 7)) (leaf 7)) (ask 17 (leaf 7) (ask 27 (leaf 7) part4_4490))))

def part4_4492 : Tree :=
  (ask 121 (ask 56 (ask 126 (ask 91 (leaf 5) part4_3904) (ask 36 part4_4477 part4_4478)) (ask 91 (ask 11 part4_4479 part4_4480) (ask 19 part4_4481 part4_4482))) (ask 19 (ask 124 (ask 84 part4_4378 part4_4483) (ask 17 (leaf 7) part4_4485)) (ask 15 (ask 50 part4_4425 part4_4487) (ask 23 part4_4488 part4_4491))))

def part4_4493 : Tree :=
  (ask 30 (leaf 5) (ask 65 (leaf 5) (ask 100 (leaf 5) (leaf 7))))

def part4_4494 : Tree :=
  (ask 105 (ask 140 (leaf 5) (ask 175 (leaf 5) (leaf 7))) (ask 140 (ask 175 (leaf 5) (leaf 7)) (leaf 7)))

def part4_4495 : Tree :=
  (ask 140 (ask 70 (leaf 5) (ask 175 (leaf 5) (leaf 7))) (ask 30 (ask 75 (ask 20 (leaf 5) (leaf 3)) (leaf 7)) (leaf 7)))

def part4_4496 : Tree :=
  (ask 19 (ask 49 (ask 84 (leaf 5) (leaf 7)) (leaf 7)) (ask 63 (ask 98 (ask 133 (leaf 5) (leaf 7)) (leaf 7)) (ask 70 (ask 140 part4_2045 (leaf 7)) (leaf 7))))

def part4_4497 : Tree :=
  (ask 84 (ask 34 (leaf 5) (leaf 7)) (leaf 7))

def part4_4498 : Tree :=
  (ask 6 (leaf 7) (ask 13 (ask 63 (ask 98 (leaf 5) (leaf 7)) (leaf 7)) (ask 20 (ask 35 part4_3880 (leaf 7)) (ask 49 part4_4497 (leaf 7)))))

def part4_4499 : Tree :=
  (ask 78 (ask 63 (ask 98 (leaf 5) (ask 133 (leaf 5) (leaf 7))) (ask 98 (ask 133 (leaf 5) (leaf 7)) (leaf 7))) (ask 50 (ask 35 (ask 70 (leaf 5) (leaf 7)) (leaf 7)) (ask 63 (ask 98 part4_4434 (leaf 7)) (leaf 7))))

def part4_4500 : Tree :=
  (ask 50 (leaf 5) (leaf 7))

def part4_4501 : Tree :=
  (ask 98 (ask 23 (leaf 5) (leaf 7)) (leaf 7))

def part4_4502 : Tree :=
  (ask 4 (ask 49 (ask 29 (ask 32 (leaf 7) part4_659) (leaf 7)) (leaf 7)) (ask 26 (ask 56 (ask 36 (leaf 5) (leaf 7)) (leaf 7)) (ask 35 (ask 40 part4_4500 (leaf 7)) (ask 63 part4_4501 (leaf 7)))))

def part4_4503 : Tree :=
  (ask 30 (ask 35 (ask 70 (ask 40 (leaf 5) part4_4454) (ask 105 part4_3812 (leaf 7))) (ask 70 (ask 105 part4_3812 (leaf 7)) (leaf 7))) (ask 22 (ask 42 (ask 37 part4_3666 (leaf 7)) (leaf 7)) (ask 17 (leaf 7) (ask 27 (leaf 7) part4_4502))))

def part4_4504 : Tree :=
  (ask 49 (ask 29 (leaf 5) (ask 64 (leaf 5) (ask 99 (leaf 5) (leaf 7)))) (ask 119 (ask 154 (leaf 5) (ask 189 (leaf 5) (leaf 7))) (ask 154 (ask 189 (leaf 5) (leaf 7)) (leaf 7))))

def part4_4505 : Tree :=
  (ask 49 (ask 189 (ask 119 (leaf 5) (ask 154 (leaf 5) (leaf 7))) (ask 154 (ask 64 part4_2847 (leaf 7)) (leaf 7))) (ask 63 (ask 98 (ask 133 (leaf 5) (leaf 7)) (leaf 7)) (ask 119 (ask 154 part4_3623 (leaf 7)) (leaf 7))))

def part4_4506 : Tree :=
  (ask 68 (ask 63 (ask 98 (leaf 5) (ask 133 (leaf 5) (leaf 7))) (ask 98 (ask 133 (leaf 5) (leaf 7)) (leaf 7))) (ask 54 (ask 49 (ask 84 (leaf 5) (leaf 7)) (leaf 7)) (ask 63 (ask 98 part4_4434 (leaf 7)) (leaf 7))))

def part4_4507 : Tree :=
  (ask 77 (ask 22 (leaf 5) (leaf 7)) (leaf 7))

def part4_4508 : Tree :=
  (ask 4 (ask 49 (ask 44 (ask 18 (leaf 7) part4_84) (leaf 7)) (leaf 7)) (ask 26 (ask 56 (ask 36 (leaf 5) (leaf 7)) (leaf 7)) (ask 35 (ask 30 part4_4429 (leaf 7)) (ask 42 part4_4507 (leaf 7)))))

def part4_4509 : Tree :=
  (ask 29 (ask 49 (ask 84 (ask 44 (leaf 5) part4_2367) (ask 119 part4_3602 (leaf 7))) (ask 84 (ask 119 part4_3602 (leaf 7)) (leaf 7))) (ask 23 (ask 63 (ask 43 part4_3687 (leaf 7)) (leaf 7)) (ask 3 (leaf 7) (ask 13 (leaf 7) part4_4508))))

def part4_4510 : Tree :=
  (ask 98 (ask 133 (ask 168 (leaf 5) (leaf 7)) (leaf 7)) (leaf 7))

def part4_4511 : Tree :=
  (ask 17 (ask 63 (ask 98 (ask 24 (leaf 7) part4_151) (leaf 7)) (leaf 7)) (ask 52 (ask 63 (ask 98 part4_359 (leaf 7)) (leaf 7)) (ask 63 (ask 98 part4_3767 part4_3611) (ask 35 part4_4056 part4_4510))))

def part4_4512 : Tree :=
  (ask 68 (leaf 5) (ask 103 (leaf 5) (leaf 7)))

def part4_4513 : Tree :=
  (ask 168 (leaf 5) (ask 203 (leaf 5) (leaf 7)))

def part4_4514 : Tree :=
  (ask 93 (ask 98 (leaf 5) (leaf 7)) (leaf 7))

def part4_4515 : Tree :=
  (ask 133 (ask 58 (leaf 5) (leaf 7)) (leaf 7))

def part4_4516 : Tree :=
  (ask 98 (ask 43 (leaf 5) (leaf 7)) (leaf 7))

def part4_4517 : Tree :=
  (ask 17 (ask 42 (ask 37 (ask 45 (leaf 7) part4_1083) (leaf 7)) (leaf 7)) (ask 29 (ask 49 (ask 44 (leaf 5) (leaf 7)) (leaf 7)) (ask 56 (ask 26 part4_3290 (leaf 7)) (ask 63 part4_4516 (leaf 7)))))

def part4_4518 : Tree :=
  (ask 23 (ask 63 (ask 98 (ask 33 (leaf 5) part4_4512) (ask 133 part4_4513 part4_3732)) (ask 98 (ask 133 part4_4513 part4_3732) (ask 133 part4_3732 (leaf 7)))) (ask 33 (ask 63 (ask 58 part4_4373 part4_4514) (ask 98 part4_4515 (leaf 7))) (ask 20 (leaf 7) (ask 25 (leaf 7) part4_4517))))

def part4_4519 : Tree :=
  (ask 92 (ask 27 (leaf 5) (leaf 3)) (leaf 7))

def part4_4520 : Tree :=
  (ask 82 (leaf 5) (leaf 7))

def part4_4521 : Tree :=
  (ask 91 (ask 26 (leaf 5) (leaf 7)) (leaf 7))

def part4_4522 : Tree :=
  (ask 10 (ask 35 (ask 40 (ask 52 (leaf 7) part4_352) (leaf 7)) (leaf 7)) (ask 23 (ask 63 (ask 33 (leaf 5) (leaf 7)) (leaf 7)) (ask 49 (ask 29 part4_2368 (leaf 7)) (ask 56 part4_4521 (leaf 7)))))

def part4_4523 : Tree :=
  (ask 47 (ask 77 (ask 42 (ask 22 (leaf 5) part4_2895) (ask 182 part4_4519 (leaf 7))) (ask 42 (ask 112 part4_3866 (leaf 7)) (leaf 7))) (ask 22 (ask 42 (ask 77 part4_4520 (leaf 7)) (leaf 7)) (ask 27 (leaf 7) (ask 32 (leaf 7) part4_4522))))

def part4_4524 : Tree :=
  (ask 30 (leaf 5) (ask 65 (leaf 5) (leaf 7)))

def part4_4525 : Tree :=
  (ask 30 (ask 40 (leaf 5) (leaf 7)) (leaf 7))

def part4_4526 : Tree :=
  (ask 24 (ask 49 (ask 84 (leaf 5) (leaf 7)) (leaf 7)) (ask 23 (ask 63 (ask 98 (leaf 5) (leaf 7)) (leaf 7)) (ask 26 (ask 56 part4_3720 (leaf 7)) (ask 35 part4_4525 (leaf 7)))))

def part4_4527 : Tree :=
  (ask 84 (ask 24 (ask 32 (leaf 7) (ask 67 (leaf 7) (leaf 5))) (leaf 7)) (leaf 7))

def part4_4528 : Tree :=
  (ask 49 (ask 84 (ask 29 (leaf 5) (ask 64 (leaf 5) (leaf 7))) (ask 119 (ask 154 (leaf 5) (leaf 7)) (leaf 7))) (ask 84 (ask 119 (ask 154 (leaf 5) (leaf 7)) (leaf 7)) (leaf 7)))

def part4_4529 : Tree :=
  (ask 60 (leaf 7) (ask 95 (leaf 7) (leaf 5)))

def part4_4530 : Tree :=
  (ask 44 (ask 59 (leaf 5) (leaf 7)) (leaf 7))

def part4_4531 : Tree :=
  (ask 20 (leaf 7) (ask 11 (ask 56 (ask 31 part4_4529 (leaf 7)) (leaf 7)) (ask 23 (ask 63 part4_3967 (leaf 7)) (ask 49 part4_4530 (leaf 7)))))

def part4_4532 : Tree :=
  (ask 62 (leaf 7) (ask 23 (ask 63 (ask 98 (leaf 5) (leaf 7)) (leaf 7)) (ask 26 (ask 56 part4_3720 (leaf 7)) (ask 35 part4_4525 (leaf 7)))))

def part4_4533 : Tree :=
  (ask 51 (ask 61 (leaf 5) (leaf 7)) (leaf 7))

def part4_4534 : Tree :=
  (ask 26 (ask 56 (ask 91 (ask 55 part4_35 (leaf 5)) (ask 126 part4_68 (leaf 7))) (ask 91 (ask 126 part4_68 (leaf 7)) (leaf 7))) (ask 55 (leaf 7) (ask 23 (ask 63 part4_3524 (leaf 7)) (ask 56 part4_4533 (leaf 7)))))

def part4_4535 : Tree :=
  (ask 13 (ask 63 (ask 98 (ask 23 (leaf 5) part4_1444) (ask 133 part4_3703 (leaf 7))) (ask 98 (ask 133 part4_3703 (leaf 7)) (leaf 7))) (ask 11 (ask 56 (ask 25 (leaf 7) part4_4529) (leaf 7)) (ask 18 (ask 63 part4_2525 (leaf 7)) (ask 42 part4_3666 part4_3936))))

def part4_4536 : Tree :=
  (ask 10 (ask 45 (ask 35 (ask 70 part4_4524 part4_4099) (ask 70 part4_4099 (leaf 7))) (ask 27 (leaf 7) (ask 32 (leaf 7) part4_4526))) (ask 4 (ask 25 (ask 49 part4_4527 (leaf 7)) (ask 24 part4_4528 part4_4531)) (ask 20 (ask 27 (leaf 7) part4_4532) (ask 6 part4_4534 part4_4535))))

def part4_4537 : Tree :=
  (ask 15 (ask 120 (ask 35 (ask 70 part4_4493 part4_4494) (ask 105 part4_4495 part4_4496)) (ask 19 (ask 54 part4_4295 part4_4498) (ask 43 part4_4499 part4_4503))) (ask 19 (ask 124 (ask 84 part4_4504 part4_4505) (ask 33 part4_4506 part4_4509)) (ask 3 (ask 10 part4_4511 part4_4518) (ask 17 part4_4523 part4_4536))))

def part4_4538 : Tree :=
  (ask 9 (ask 154 (ask 119 (ask 49 part4_4396 part4_4397) (ask 49 part4_4398 part4_4403)) (ask 33 (ask 99 part4_4407 part4_4413) (ask 99 part4_4421 part4_4432))) (ask 8 (ask 63 (ask 133 part4_4433 part4_4439) (ask 68 part4_4444 part4_4458)) (ask 12 (ask 57 part4_4466 part4_4476) (ask 16 part4_4492 part4_4537))))

def part4_4539 : Tree :=
  (ask 28 (ask 63 (ask 98 (ask 168 part4_3979 part4_3992) (ask 168 part4_4004 part4_4024)) (ask 133 (ask 98 part4_4037 part4_4060) (ask 2 part4_4083 part4_4134))) (ask 5 (ask 35 (ask 105 part4_4150 part4_4175) (ask 12 part4_4203 part4_4247)) (ask 1 (ask 85 part4_4266 part4_4327) (ask 2 part4_4395 part4_4538))))

def part4_4540 : Tree :=
  (ask 0 (ask 7 (ask 14 (ask 21 part4_750 part4_1011) (ask 49 part4_1259 part4_1453)) (ask 3 (ask 87 part4_1731 part4_1922) (ask 115 part4_2094 part4_2376))) (ask 7 (ask 4 (ask 130 part4_2651 part4_2844) (ask 102 part4_3018 part4_3297)) (ask 14 (ask 49 part4_3471 part4_3737) (ask 21 part4_3973 part4_4539))))

def errors4 : Tree := part4_4540

end TetraStereo.Combinatorics.Universal.Recover.Adaptive
