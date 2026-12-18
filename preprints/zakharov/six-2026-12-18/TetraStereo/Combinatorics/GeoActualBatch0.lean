import TetraStereo.Combinatorics.GeoActualData

namespace Zakharov.Actual
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

def block0 : List Entry :=
  [⟨604955,[(.rotate (.rotate (.split 2112 (.leaf 17 15 15) (.leaf 18 15 14)))),(.leaf 14 14 17),(.leaf 13 13 16),(.leaf 11 11 15),(.leaf 10 10 14)]⟩,
   ⟨617355,[(.rotate (.rotate (.split 3170 (.leaf 17 15 15) (.leaf 18 15 14)))),(.leaf 14 14 17),(.leaf 13 13 16),(.leaf 12 12 15),(.leaf 11 11 14)]⟩,
   ⟨154355,[(.rotate (.rotate (.split 3136 (.leaf 18 14 15) (.rotate (.split 33551261 (.leaf 13 14 20) (.leaf 14 14 18)))))),(.rotate (.rotate (.split 3136 (.leaf 18 13 14) (.rotate (.split 33553309 (.leaf 12 13 20) (.leaf 13 13 18)))))),(.split 33554397 (.leaf 11 13 19) (.leaf 12 13 17)),(.leaf 11 11 18),(.leaf 9 10 17)]⟩,
   ⟨614355,[(.leaf 14 14 18),(.leaf 13 13 17),(.leaf 12 12 16),(.leaf 11 11 15),(.leaf 9 9 14)]⟩]
theorem check0 : block0.all valid = true := by decide +kernel

def block4 : List Entry :=
  [⟨232435,[(.rotate (.rotate (.split 3136 (.leaf 17 15 15) (.split 3247203 (.leaf 17 15 14) (.leaf 19 15 13))))),(.rotate (.rotate (.split 3136 (.leaf 17 14 14) (.leaf 18 14 13)))),(.rotate (.rotate (.split 64 (.leaf 17 13 13) (.leaf 18 13 12)))),(.leaf 11 11 17),(.leaf 10 10 16)]⟩,
   ⟨619915,[(.rotate (.rotate (.split 3170 (.leaf 17 15 14) (.leaf 19 15 13)))),(.leaf 13 13 18),(.leaf 13 12 18),(.leaf 11 11 17),(.leaf 10 9 16)]⟩,
   ⟨232415,[(.rotate (.rotate (.split 3136 (.leaf 17 15 15) (.split 3247203 (.leaf 17 15 14) (.leaf 19 15 13))))),(.leaf 13 14 18),(.rotate (.rotate (.split 64 (.leaf 17 13 13) (.leaf 18 13 12)))),(.leaf 11 11 17),(.leaf 10 10 16)]⟩,
   ⟨619815,[(.rotate (.rotate (.split 3170 (.leaf 17 15 15) (.split 3247203 (.leaf 17 15 14) (.leaf 19 15 13))))),(.rotate (.rotate (.split 1122 (.leaf 17 14 14) (.leaf 18 14 13)))),(.rotate (.rotate (.split 1122 (.leaf 17 13 13) (.leaf 18 13 12)))),(.leaf 11 12 17),(.leaf 10 11 16)]⟩]
theorem check4 : block4.all valid = true := by decide +kernel

def block8 : List Entry :=
  [⟨616715,[(.rotate (.rotate (.split 3170 (.leaf 17 14 15) (.leaf 19 14 14)))),(.leaf 13 14 18),(.leaf 12 13 18),(.leaf 10 12 17),(.leaf 9 11 16)]⟩,
   ⟨154215,[(.rotate (.rotate (.split 64 (.rotate (.split 31456152 (.leaf 13 16 18) (.leaf 14 16 15))) (.rotate (.split 31457181 (.rotate (.rotate (.split 3247203 (.leaf 18 13 15) (.leaf 20 13 14)))) (.leaf 14 15 18)))))),(.rotate (.rotate (.split 64 (.rotate (.split 33553308 (.leaf 12 15 18) (.leaf 13 15 12))) (.rotate (.split 33553308 (.rotate (.rotate (.split 3247203 (.leaf 18 12 14) (.leaf 20 12 13)))) (.leaf 13 14 18)))))),(.split 33554397 (.rotate (.rotate (.split 64 (.leaf 18 11 14) (.leaf 19 11 13)))) (.leaf 12 14 17)),(.leaf 10 12 18),(.leaf 9 11 17)]⟩,
   ⟨109215,[(.split 31457181 (.rotate (.rotate (.split 30307229 (.rotate (.rotate (.split 2268391 (.leaf 18 16 13) (.leaf 19 16 12)))) (.rotate (.rotate (.split 2268391 (.leaf 16 17 13) (.leaf 18 17 12))))))) (.rotate (.rotate (.split 31190975 (.leaf 14 14 19) (.leaf 15 14 18))))),(.split 33553308 (.rotate (.rotate (.split 33554429 (.rotate (.rotate (.split 1082471 (.leaf 17 16 12) (.leaf 18 16 11)))) (.rotate (.rotate (.split 1082471 (.leaf 13 17 12) (.leaf 17 17 11))))))) (.rotate (.rotate (.split 31457279 (.leaf 14 13 18) (.leaf 15 13 17))))),(.rotate (.rotate (.split 30307228 (.leaf 14 12 17) (.leaf 15 12 16)))),(.leaf 10 16 15),(.leaf 9 15 14)]⟩,
   ⟨232395,[(.rotate (.rotate (.split 3136 (.leaf 17 15 15) (.split 3247203 (.leaf 17 15 14) (.leaf 19 15 13))))),(.leaf 13 14 18),(.rotate (.rotate (.split 64 (.leaf 17 13 13) (.leaf 18 13 12)))),(.leaf 11 11 17),(.leaf 10 10 16)]⟩]
theorem check8 : block8.all valid = true := by decide +kernel

def block12 : List Entry :=
  [⟨187395,[(.rotate (.rotate (.split 30307229 (.rotate (.rotate (.split 1048608 (.leaf 17 15 15) (.leaf 18 15 14)))) (.rotate (.rotate (.split 1082403 (.leaf 14 16 15) (.leaf 17 16 14))))))),(.leaf 13 17 15),(.rotate (.rotate (.split 33554429 (.leaf 14 13 16) (.leaf 15 13 15)))),(.leaf 11 15 14),(.leaf 10 13 13)]⟩,
   ⟨619795,[(.rotate (.rotate (.split 3170 (.leaf 17 15 15) (.split 3247203 (.leaf 17 15 14) (.leaf 19 15 13))))),(.rotate (.rotate (.split 1122 (.leaf 17 14 14) (.leaf 18 14 13)))),(.leaf 12 13 18),(.leaf 11 12 17),(.leaf 10 11 16)]⟩,
   ⟨187295,[(.rotate (.split 32 (.rotate (.split 30171664 (.leaf 15 15 17) (.leaf 16 15 14))) (.rotate (.split 30307229 (.rotate (.rotate (.split 3247203 (.leaf 18 15 14) (.leaf 19 15 13)))) (.rotate (.rotate (.split 3247203 (.leaf 15 16 14) (.leaf 18 16 13)))))))),(.rotate (.rotate (.split 30307228 (.rotate (.rotate (.split 1048576 (.leaf 17 14 14) (.leaf 18 14 13)))) (.rotate (.rotate (.split 1048577 (.leaf 14 15 14) (.leaf 17 15 13))))))),(.rotate (.rotate (.split 33554429 (.leaf 14 12 17) (.leaf 15 12 16)))),(.leaf 11 16 14),(.leaf 10 15 13)]⟩,
   ⟨231795,[(.rotate (.rotate (.split 3136 (.leaf 17 14 15) (.split 3247203 (.leaf 17 14 14) (.leaf 20 14 13))))),(.rotate (.rotate (.split 3136 (.leaf 17 13 14) (.leaf 19 13 13)))),(.leaf 11 13 18),(.leaf 10 11 18),(.leaf 9 10 17)]⟩]
theorem check12 : block12.all valid = true := by decide +kernel

def block16 : List Entry :=
  [⟨616795,[(.leaf 14 14 19),(.leaf 13 13 18),(.leaf 11 12 18),(.leaf 10 11 17),(.leaf 9 9 16)]⟩,
   ⟨604295,[(.rotate (.rotate (.split 2112 (.leaf 17 14 15) (.leaf 19 14 14)))),(.leaf 13 14 18),(.leaf 11 13 18),(.leaf 10 11 17),(.leaf 9 10 16)]⟩,
   ⟨154295,[(.rotate (.rotate (.split 3136 (.leaf 18 14 15) (.split 3247203 (.leaf 18 14 14) (.leaf 20 14 13))))),(.rotate (.rotate (.split 3136 (.leaf 18 13 14) (.rotate (.split 33554367 (.leaf 12 13 20) (.leaf 13 13 18)))))),(.leaf 11 13 19),(.leaf 10 11 18),(.leaf 9 10 17)]⟩,
   ⟨171795,[(.rotate (.rotate (.split 30307229 (.rotate (.rotate (.split 3145761 (.leaf 18 15 14) (.leaf 19 15 13)))) (.rotate (.rotate (.split 3145761 (.leaf 15 16 14) (.leaf 18 16 13))))))),(.leaf 13 17 15),(.leaf 11 17 15),(.leaf 10 15 14),(.leaf 9 14 13)]⟩]
theorem check16 : block16.all valid = true := by decide +kernel

def block20 : List Entry :=
  [⟨109295,[(.rotate (.rotate (.split 30307229 (.rotate (.rotate (.split 3145761 (.leaf 17 16 14) (.leaf 18 16 13)))) (.rotate (.rotate (.split 3145761 (.leaf 15 17 14) (.leaf 17 17 13))))))),(.split 33554367 (.rotate (.rotate (.split 33554429 (.leaf 16 12 17) (.leaf 17 12 16)))) (.leaf 13 17 15)),(.leaf 11 16 15),(.leaf 10 15 15),(.leaf 9 13 14)]⟩,
   ⟨187195,[(.rotate (.split 32 (.rotate (.split 30171664 (.leaf 15 15 17) (.leaf 16 15 14))) (.rotate (.split 30307229 (.rotate (.rotate (.split 3247203 (.leaf 18 15 14) (.rotate (.split 29224826 (.leaf 14 13 20) (.leaf 15 13 19)))))) (.rotate (.rotate (.split 3247203 (.leaf 15 16 14) (.leaf 18 16 13)))))))),(.rotate (.split 1048576 (.rotate (.split 25981852 (.leaf 14 14 17) (.leaf 15 14 14))) (.rotate (.split 30307228 (.rotate (.rotate (.split 3247203 (.leaf 18 14 13) (.leaf 19 14 12)))) (.rotate (.rotate (.split 3247203 (.leaf 15 15 13) (.leaf 18 15 12)))))))),(.rotate (.rotate (.split 33554429 (.rotate (.rotate (.split 1150051 (.leaf 17 14 12) (.leaf 18 14 11)))) (.rotate (.rotate (.split 1150055 (.leaf 13 15 12) (.leaf 17 15 11))))))),(.rotate (.rotate (.split 33554429 (.leaf 13 11 17) (.leaf 14 11 16)))),(.leaf 10 16 13)]⟩,
   ⟨108995,[(.rotate (.rotate (.split 30307229 (.rotate (.rotate (.split 2097184 (.rotate (.split 29224826 (.leaf 15 14 18) (.leaf 16 14 16))) (.split 3247203 (.leaf 18 16 13) (.rotate (.split 29224826 (.rotate (.rotate (.split 7576807 (.leaf 19 15 12) (.leaf 21 15 11)))) (.leaf 16 12 19))))))) (.rotate (.rotate (.split 2097185 (.leaf 15 17 14) (.split 3247203 (.leaf 15 17 13) (.leaf 18 17 12)))))))),(.rotate (.rotate (.split 33554429 (.rotate (.rotate (.split 1150051 (.rotate (.split 30307226 (.leaf 15 12 18) (.leaf 16 12 15))) (.rotate (.split 30307230 (.rotate (.rotate (.split 3382503 (.leaf 19 15 11) (.leaf 20 15 10)))) (.leaf 16 11 18)))))) (.rotate (.rotate (.split 1150055 (.leaf 13 17 12) (.leaf 17 17 11))))))),(.rotate (.rotate (.split 30307228 (.rotate (.rotate (.split 35939 (.leaf 18 14 11) (.leaf 19 14 10)))) (.rotate (.rotate (.split 35939 (.leaf 15 15 11) (.leaf 18 15 10))))))),(.rotate (.rotate (.split 33554429 (.rotate (.rotate (.split 1123 (.leaf 17 14 10) (.leaf 18 14 9)))) (.rotate (.rotate (.split 1123 (.leaf 11 15 10) (.leaf 17 15 9))))))),(.rotate (.rotate (.split 33554429 (.leaf 13 9 17) (.leaf 14 9 16))))]⟩,
   ⟨619951,[(.leaf 15 14 18),(.leaf 14 13 17),(.leaf 12 12 16),(.leaf 11 11 15),(.leaf 10 9 15)]⟩]
theorem check20 : block20.all valid = true := by decide +kernel

def block24 : List Entry :=
  [⟨2107351,[(.split 64 (.rotate (.rotate (.split 1150183 (.leaf 14 15 15) (.leaf 18 15 14)))) (.split 33554397 (.leaf 14 15 18) (.leaf 15 15 17))),(.leaf 14 14 17),(.leaf 12 12 17),(.leaf 11 11 16),(.leaf 10 10 14)]⟩,
   ⟨622431,[(.rotate (.rotate (.split 3170 (.leaf 17 15 14) (.leaf 19 15 13)))),(.leaf 14 13 18),(.leaf 12 12 18),(.leaf 11 11 17),(.leaf 10 9 16)]⟩,
   ⟨619931,[(.leaf 15 14 18),(.leaf 14 13 17),(.leaf 12 12 16),(.leaf 11 11 15),(.leaf 10 9 15)]⟩,
   ⟨607431,[(.rotate (.rotate (.split 2112 (.leaf 17 15 15) (.leaf 18 15 14)))),(.leaf 14 14 17),(.leaf 12 13 16),(.leaf 11 11 15),(.leaf 10 10 15)]⟩]
theorem check24 : block24.all valid = true := by decide +kernel

def block28 : List Entry :=
  [⟨232431,[(.rotate (.rotate (.split 3136 (.leaf 17 15 15) (.leaf 18 15 14)))),(.leaf 14 14 17),(.leaf 12 13 16),(.leaf 11 11 15),(.leaf 10 10 15)]⟩,
   ⟨619831,[(.rotate (.rotate (.split 3170 (.leaf 17 15 15) (.leaf 18 15 14)))),(.leaf 14 14 17),(.leaf 13 13 16),(.leaf 11 12 15),(.leaf 10 11 15)]⟩,
   ⟨2107331,[(.split 1024 (.leaf 15 15 17) (.rotate (.split 2097152 (.rotate (.split 16777216 .stop (.rotate (.split 33554367 (.leaf 14 15 18) (.leaf 15 15 17))))) (.rotate (.split 16777216 (.leaf 18 15 11) (.rotate (.split 33554333 (.leaf 14 15 18) (.leaf 15 15 17)))))))),(.leaf 14 14 17),(.leaf 13 12 17),(.leaf 11 11 16),(.leaf 10 10 14)]⟩,
   ⟨616731,[(.leaf 14 15 18),(.leaf 13 14 17),(.leaf 12 13 16),(.leaf 10 12 15),(.leaf 9 11 15)]⟩]
theorem check28 : block28.all valid = true := by decide +kernel

def block32 : List Entry :=
  [⟨2104231,[(.leaf 14 15 18),(.leaf 13 14 17),(.leaf 12 12 17),(.leaf 10 11 16),(.leaf 9 10 14)]⟩,
   ⟨2091731,[(.split 2097152 (.rotate (.rotate (.split 15965287 (.leaf 15 14 16) (.leaf 18 14 15)))) (.rotate (.split 262144 (.rotate (.rotate (.split 33554430 (.leaf 13 16 18) (.leaf 14 16 16)))) (.leaf 15 18 14)))),(.leaf 13 15 17),(.leaf 12 13 17),(.leaf 10 12 16),(.leaf 9 11 14)]⟩,
   ⟨154231,[(.rotate (.rotate (.split 64 (.rotate (.split 31456156 (.leaf 13 16 18) (.leaf 14 16 15))) (.rotate (.split 31456156 (.leaf 13 15 19) (.leaf 14 15 18)))))),(.split 1024 (.leaf 13 15 17) (.rotate (.split 2097152 (.rotate (.rotate (.split 33554430 (.leaf 12 15 18) (.leaf 13 15 16)))) (.split 3248128 (.leaf 14 18 13) (.leaf 15 18 12))))),(.rotate (.rotate (.split 64 (.leaf 17 12 14) (.leaf 18 12 13)))),(.leaf 10 12 17),(.leaf 9 11 16)]⟩,
   ⟨109231,[(.split 31456156 (.split 32405503 (.rotate (.rotate (.split 33554365 (.leaf 16 12 19) (.leaf 17 12 18)))) (.leaf 13 19 15)) (.rotate (.rotate (.split 31453119 (.leaf 14 14 19) (.leaf 15 14 18))))),(.rotate (.rotate (.split 30307228 (.leaf 14 13 18) (.leaf 15 13 17)))),(.rotate (.rotate (.split 33554429 (.leaf 14 12 17) (.leaf 15 12 16)))),(.leaf 10 16 14),(.leaf 9 15 13)]⟩]
theorem check32 : block32.all valid = true := by decide +kernel

def block36 : List Entry :=
  [⟨622411,[(.rotate (.rotate (.split 3170 (.leaf 17 15 14) (.leaf 19 15 13)))),(.leaf 14 13 18),(.leaf 12 12 18),(.leaf 11 11 17),(.leaf 10 9 16)]⟩,
   ⟨232411,[(.rotate (.rotate (.split 3136 (.leaf 17 15 15) (.leaf 18 15 14)))),(.leaf 14 14 17),(.leaf 12 13 16),(.leaf 11 11 15),(.leaf 10 10 15)]⟩,
   ⟨952811,[(.rotate (.rotate (.split 33554367 (.split 30307292 (.rotate (.split 4194304 (.rotate (.rotate (.split 33554427 (.leaf 13 16 18) (.leaf 14 16 17)))) (.rotate (.split 8388608 (.leaf 18 14 15) (.split 4194304 (.rotate (.split 29224827 (.leaf 13 16 18) (.leaf 14 16 17))) (.leaf 18 14 15)))))) (.rotate (.rotate (.split 7441511 (.leaf 15 15 16) (.leaf 17 15 15))))) (.rotate (.rotate (.split 7602175 (.rotate (.rotate (.split 4194304 (.rotate (.split 25988351 (.leaf 13 16 16) (.leaf 16 16 12))) (.leaf 16 16 15)))) (.rotate (.rotate (.split 33553304 (.leaf 13 17 16) (.leaf 15 17 12)))))))))),(.rotate (.rotate (.split 33554397 (.rotate (.rotate (.split 2228256 (.rotate (.split 30307262 (.leaf 13 15 17) (.leaf 14 15 16))) (.rotate (.split 30307262 (.leaf 13 14 18) (.leaf 14 14 17)))))) (.rotate (.rotate (.split 3407871 (.leaf 14 15 15) (.leaf 16 15 14))))))),(.rotate (.rotate (.split 33553373 (.leaf 13 13 17) (.leaf 14 13 16)))),(.leaf 12 16 13),(.leaf 11 14 12)]⟩,
   ⟨2140311,[(.rotate (.rotate (.split 33554397 (.rotate (.split 4194304 (.rotate (.split 16777216 .stop (.rotate (.split 33554366 (.leaf 12 16 18) (.leaf 14 16 17))))) (.rotate (.split 16777216 (.leaf 18 14 14) (.split 8388608 (.leaf 18 14 15) (.rotate (.rotate (.split 64 (.rotate (.split 4194304 (.rotate (.split 32440319 (.leaf 13 16 18) (.leaf 14 16 14))) (.leaf 18 14 15))) (.split 4 (.rotate (.split 4194304 (.rotate (.split 32440319 (.leaf 13 16 18) (.leaf 14 16 14))) (.leaf 18 14 15))) (.leaf 15 18 14)))))))))) (.rotate (.rotate (.split 7847935 (.leaf 15 15 16) (.leaf 17 15 15))))))),(.rotate (.rotate (.split 33553372 (.rotate (.rotate (.split 2228256 (.leaf 17 13 15) (.leaf 18 13 14)))) (.rotate (.rotate (.split 3382767 (.leaf 15 14 15) (.leaf 17 14 14))))))),(.leaf 13 17 13),(.leaf 12 16 11),(.leaf 11 14 10)]⟩]
theorem check36 : block36.all valid = true := by decide +kernel

def block40 : List Entry :=
  [⟨622311,[(.rotate (.rotate (.split 3170 (.leaf 17 15 15) (.split 3247203 (.leaf 17 15 14) (.leaf 19 15 13))))),(.rotate (.rotate (.split 1122 (.leaf 17 14 14) (.leaf 18 14 13)))),(.rotate (.rotate (.split 1122 (.leaf 17 13 13) (.leaf 18 13 12)))),(.leaf 11 12 17),(.leaf 10 11 16)]⟩,
   ⟨619811,[(.rotate (.rotate (.split 3170 (.leaf 17 15 15) (.leaf 18 15 14)))),(.leaf 14 14 17),(.leaf 13 13 16),(.leaf 11 12 15),(.leaf 10 11 15)]⟩,
   ⟨2107311,[(.split 64 (.rotate (.rotate (.split 1150183 (.leaf 14 15 15) (.leaf 18 15 14)))) (.rotate (.split 2097152 (.rotate (.split 16777216 .stop (.rotate (.split 33554427 (.leaf 14 15 18) (.leaf 15 15 17))))) (.rotate (.split 16777216 (.leaf 18 15 11) (.rotate (.split 33554427 (.leaf 14 15 18) (.leaf 15 15 17)))))))),(.leaf 14 14 17),(.leaf 13 12 17),(.leaf 11 11 16),(.leaf 10 10 14)]⟩,
   ⟨619311,[(.leaf 14 14 19),(.leaf 13 13 18),(.leaf 11 12 18),(.leaf 10 11 17),(.leaf 9 9 16)]⟩]
theorem check40 : block40.all valid = true := by decide +kernel

def block44 : List Entry :=
  [⟨606811,[(.rotate (.rotate (.split 2112 (.leaf 17 14 15) (.leaf 19 14 14)))),(.leaf 13 14 18),(.leaf 11 13 18),(.leaf 10 11 17),(.leaf 9 10 16)]⟩,
   ⟨231811,[(.rotate (.rotate (.split 3136 (.leaf 17 14 15) (.leaf 19 14 14)))),(.leaf 13 14 18),(.leaf 11 13 18),(.leaf 10 11 17),(.leaf 9 10 16)]⟩,
   ⟨154311,[(.rotate (.rotate (.split 3136 (.leaf 18 14 15) (.leaf 19 14 14)))),(.leaf 13 14 18),(.leaf 11 13 18),(.leaf 10 11 17),(.leaf 9 10 16)]⟩,
   ⟨109311,[(.split 31454105 (.rotate (.rotate (.split 33554365 (.leaf 16 13 18) (.leaf 17 13 17)))) (.leaf 14 18 15)),(.leaf 13 17 15),(.leaf 11 16 15),(.leaf 10 15 14),(.leaf 9 13 13)]⟩]
theorem check44 : block44.all valid = true := by decide +kernel

def block48 : List Entry :=
  [⟨2107211,[(.split 64 (.rotate (.rotate (.split 3251439 (.leaf 15 15 16) (.leaf 18 15 14)))) (.split 33554397 (.rotate (.split 4194304 (.rotate (.split 16777216 .stop (.rotate (.split 33554426 (.leaf 13 16 18) (.leaf 14 16 17))))) (.rotate (.split 16777216 (.leaf 18 14 12) (.split 8388608 (.leaf 18 14 13) (.rotate (.rotate (.split 262144 (.rotate (.rotate (.split 33553402 (.leaf 11 16 18) (.leaf 14 16 17)))) (.split 5610991 (.leaf 15 18 14) (.leaf 16 18 13)))))))))) (.rotate (.rotate (.split 3382767 (.leaf 14 15 16) (.leaf 17 15 14)))))),(.split 1024 (.rotate (.rotate (.split 3247335 (.leaf 14 14 15) (.leaf 17 14 13)))) (.rotate (.split 262144 (.leaf 15 17 13) (.rotate (.split 16777216 (.leaf 17 14 11) (.split 8388608 (.leaf 17 14 12) (.rotate (.split 64 (.rotate (.rotate (.split 26316007 (.leaf 14 14 15) (.leaf 17 14 14)))) (.split 33554397 (.leaf 13 15 17) (.leaf 14 15 16)))))))))),(.leaf 13 13 17),(.leaf 11 12 16),(.leaf 10 11 14)]⟩,
   ⟨1024711,[(.rotate (.rotate (.split 33554367 (.leaf 14 15 18) (.leaf 15 15 17)))),(.rotate (.rotate (.split 33554397 (.leaf 13 14 18) (.leaf 14 14 16)))),(.leaf 13 17 13),(.leaf 11 16 11),(.leaf 10 14 10)]⟩,
   ⟨187391,[(.rotate (.rotate (.split 33554367 (.rotate (.rotate (.split 32 (.leaf 17 15 15) (.leaf 18 15 14)))) (.rotate (.rotate (.split 1154287 (.leaf 14 16 15) (.leaf 17 16 14))))))),(.leaf 13 17 15),(.leaf 12 16 14),(.leaf 11 15 13),(.leaf 10 13 12)]⟩,
   ⟨2592791,[(.leaf 15 18 14),(.rotate (.rotate (.split 30171928 (.leaf 12 15 18) (.leaf 13 15 17)))),(.leaf 13 17 13),(.leaf 12 16 11),(.leaf 11 14 10)]⟩]
theorem check48 : block48.all valid = true := by decide +kernel

def block52 : List Entry :=
  [⟨622291,[(.rotate (.rotate (.split 3170 (.leaf 17 15 15) (.split 3247203 (.leaf 17 15 14) (.leaf 19 15 13))))),(.rotate (.rotate (.split 1122 (.leaf 17 14 14) (.leaf 18 14 13)))),(.leaf 12 13 18),(.leaf 11 12 17),(.leaf 10 11 16)]⟩,
   ⟨619791,[(.rotate (.rotate (.split 3170 (.leaf 17 15 15) (.leaf 18 15 14)))),(.leaf 14 14 17),(.leaf 12 13 16),(.leaf 11 12 15),(.leaf 10 11 15)]⟩,
   ⟨2107291,[(.split 4194304 (.rotate (.rotate (.split 3245155 (.leaf 16 15 15) (.leaf 18 15 14)))) (.rotate (.split 2097152 (.rotate (.split 16777216 .stop (.rotate (.split 33554363 (.leaf 14 15 18) (.leaf 15 15 17))))) (.leaf 15 18 14)))),(.leaf 14 14 17),(.leaf 12 12 17),(.leaf 11 11 16),(.leaf 10 10 14)]⟩,
   ⟨187291,[(.rotate (.rotate (.split 33554367 (.rotate (.rotate (.split 2097184 (.rotate (.split 30307292 (.leaf 14 15 18) (.leaf 15 15 14))) (.rotate (.split 30307292 (.leaf 14 14 19) (.leaf 15 14 18)))))) (.rotate (.rotate (.split 3251439 (.leaf 15 16 15) (.rotate (.rotate (.split 33553304 (.leaf 13 18 16) (.leaf 14 18 12)))))))))),(.rotate (.rotate (.split 33554397 (.rotate (.rotate (.split 1048576 (.leaf 17 14 14) (.leaf 18 14 13)))) (.rotate (.rotate (.split 1154287 (.leaf 13 15 14) (.leaf 17 15 13))))))),(.leaf 12 17 14),(.leaf 11 16 13),(.leaf 10 15 12)]⟩]
theorem check52 : block52.all valid = true := by decide +kernel

def block56 : List Entry :=
  [⟨622191,[(.rotate (.rotate (.split 65 (.rotate (.rotate (.split 3251439 (.leaf 15 17 15) (.leaf 16 17 14)))) (.split 3247203 (.leaf 17 15 15) (.split 7576807 (.leaf 18 15 14) (.leaf 19 15 13)))))),(.rotate (.rotate (.split 1122 (.rotate (.split 33553304 (.leaf 13 15 17) (.leaf 14 15 12))) (.rotate (.rotate (.split 3346433 (.leaf 13 18 14) (.leaf 14 18 13))))))),(.rotate (.rotate (.split 1058 (.leaf 16 13 14) (.rotate (.split 33554396 (.leaf 12 13 18) (.leaf 13 13 17)))))),(.leaf 11 13 17),(.leaf 10 12 16)]⟩,
   ⟨1027191,[(.split 4194304 (.rotate (.rotate (.split 33554397 (.leaf 14 15 18) (.leaf 15 15 16)))) (.rotate (.split 8388608 (.leaf 18 15 13) (.rotate (.split 4194304 (.rotate (.rotate (.split 15827969 (.leaf 14 15 15) (.leaf 18 15 14)))) (.split 2097152 (.leaf 15 15 17) (.rotate (.split 64 (.rotate (.split 4194304 (.leaf 18 15 14) (.split 2097152 (.rotate (.split 32276479 (.leaf 14 15 18) (.leaf 15 15 14))) (.leaf 18 15 14)))) (.rotate (.split 4194304 (.leaf 18 15 14) (.split 2097152 (.rotate (.split 32269115 (.leaf 14 15 18) (.leaf 15 15 16))) (.leaf 18 15 14)))))))))))),(.rotate (.rotate (.split 25977624 (.leaf 13 14 18) (.leaf 14 14 17)))),(.leaf 13 17 13),(.leaf 11 16 12),(.leaf 10 14 11)]⟩,
   ⟨2214691,[(.leaf 15 18 14),(.leaf 14 18 13),(.leaf 13 17 13),(.leaf 11 16 11),(.leaf 10 14 10)]⟩,
   ⟨187191,[(.rotate (.rotate (.split 33554367 (.rotate (.rotate (.split 2097184 (.rotate (.split 30307292 (.leaf 14 15 18) (.leaf 15 15 14))) (.rotate (.split 30307292 (.rotate (.rotate (.split 7576807 (.leaf 19 14 14) (.leaf 20 14 13)))) (.leaf 15 14 18)))))) (.rotate (.rotate (.split 3251439 (.leaf 15 16 15) (.rotate (.rotate (.split 33553304 (.leaf 13 18 16) (.leaf 14 18 12)))))))))),(.rotate (.rotate (.split 33554397 (.rotate (.rotate (.split 2097152 (.rotate (.split 30307262 (.leaf 13 14 18) (.leaf 14 14 15))) (.rotate (.split 30307262 (.leaf 13 13 19) (.leaf 14 13 18)))))) (.rotate (.rotate (.split 3251439 (.leaf 14 15 14) (.leaf 17 15 13))))))),(.rotate (.rotate (.split 33553373 (.split 30308286 (.leaf 12 13 18) (.leaf 13 13 17)) (.rotate (.rotate (.split 3212391 (.leaf 14 14 13) (.leaf 17 14 12))))))),(.leaf 11 17 13),(.leaf 10 16 12)]⟩]
theorem check56 : block56.all valid = true := by decide +kernel

def block60 : List Entry :=
  [⟨2152091,[(.leaf 14 18 15),(.leaf 13 18 14),(.leaf 13 17 13),(.leaf 11 16 12),(.leaf 10 15 11)]⟩,
   ⟨619091,[(.rotate (.rotate (.split 65 (.leaf 17 14 16) (.split 3247203 (.leaf 17 14 15) (.leaf 19 14 14))))),(.rotate (.rotate (.split 1122 (.leaf 17 13 15) (.leaf 18 13 14)))),(.rotate (.rotate (.split 1058 (.leaf 16 12 14) (.leaf 18 12 13)))),(.leaf 10 13 17),(.leaf 9 12 16)]⟩,
   ⟨2106591,[(.rotate (.rotate (.split 64 (.rotate (.split 31456152 (.leaf 13 16 18) (.leaf 14 16 15))) (.rotate (.split 31457181 (.leaf 13 15 19) (.leaf 14 15 18)))))),(.split 33554428 (.rotate (.rotate (.split 96 (.leaf 18 12 15) (.leaf 19 12 14)))) (.leaf 13 15 17)),(.leaf 12 13 18),(.leaf 10 12 17),(.leaf 9 11 16)]⟩,
   ⟨154091,[(.rotate (.rotate (.split 3247203 (.rotate (.split 31457181 (.leaf 13 16 18) (.leaf 14 16 15))) (.rotate (.split 31457181 (.leaf 13 15 19) (.leaf 14 15 18)))))),(.rotate (.split 3211264 (.rotate (.rotate (.split 33554428 (.leaf 12 15 18) (.leaf 13 15 17)))) (.split 3382503 (.leaf 15 18 12) (.leaf 16 18 11)))),(.split 33554430 (.rotate (.rotate (.split 64 (.leaf 17 11 15) (.leaf 18 11 14)))) (.leaf 12 15 16)),(.leaf 10 13 17),(.leaf 9 12 16)]⟩]
theorem check60 : block60.all valid = true := by decide +kernel

def block64 : List Entry :=
  [⟨2511591,[(.leaf 14 18 15),(.leaf 13 18 14),(.leaf 12 17 13),(.leaf 10 16 12),(.leaf 9 14 11)]⟩,
   ⟨199091,[(.rotate (.split 3211296 (.leaf 17 16 14) (.leaf 18 16 13))),(.leaf 13 17 15),(.leaf 12 17 14),(.leaf 10 15 14),(.leaf 9 15 12)]⟩,
   ⟨184091,[(.rotate (.rotate (.split 33554367 (.rotate (.rotate (.split 3211296 (.leaf 18 15 14) (.rotate (.split 30307292 (.leaf 14 13 20) (.leaf 15 13 18)))))) (.rotate (.rotate (.split 3247335 (.leaf 15 16 14) (.leaf 18 16 13))))))),(.rotate (.rotate (.split 33554397 (.rotate (.rotate (.split 3211264 (.leaf 18 14 13) (.leaf 19 14 12)))) (.leaf 15 13 17)))),(.rotate (.rotate (.split 33553373 (.leaf 13 12 18) (.leaf 14 12 17)))),(.leaf 10 17 13),(.leaf 9 16 12)]⟩,
   ⟨109091,[(.rotate (.rotate (.split 33554365 (.rotate (.rotate (.split 3211296 (.rotate (.split 30307294 (.leaf 15 14 18) (.leaf 16 14 15))) (.rotate (.split 30307294 (.rotate (.rotate (.split 7576807 (.leaf 19 15 13) (.leaf 20 15 12)))) (.leaf 16 13 18)))))) (.rotate (.rotate (.split 3247335 (.leaf 15 17 14) (.rotate (.rotate (.split 33553372 (.leaf 12 18 17) (.leaf 13 18 12)))))))))),(.rotate (.rotate (.split 30307228 (.rotate (.rotate (.split 3211264 (.leaf 18 14 13) (.leaf 19 14 12)))) (.rotate (.rotate (.split 3211264 (.leaf 15 15 13) (.leaf 18 15 12))))))),(.split 33554430 (.rotate (.rotate (.split 33554429 (.leaf 14 11 18) (.leaf 15 11 17)))) (.leaf 12 18 13)),(.leaf 10 17 14),(.leaf 9 16 13)]⟩]
theorem check64 : block64.all valid = true := by decide +kernel

def block68 : List Entry :=
  [⟨265271,[(.rotate (.split 32 (.rotate (.split 32404248 (.leaf 14 16 17) (.leaf 15 16 13))) (.rotate (.split 33554367 (.rotate (.rotate (.split 3247203 (.leaf 18 14 15) (.rotate (.split 30307292 (.leaf 13 14 20) (.leaf 14 14 18)))))) (.rotate (.rotate (.split 3251439 (.leaf 15 15 15) (.leaf 18 15 14)))))))),(.rotate (.rotate (.split 33554397 (.rotate (.rotate (.split 3247203 (.leaf 18 13 14) (.leaf 19 13 13)))) (.leaf 14 14 17)))),(.rotate (.rotate (.split 33554428 (.leaf 12 13 18) (.leaf 13 13 17)))),(.leaf 12 17 11),(.leaf 11 16 10)]⟩,
   ⟨2107271,[(.rotate (.split 1150051 (.leaf 14 18 15) (.leaf 15 18 14))),(.leaf 14 14 17),(.leaf 13 12 17),(.leaf 11 11 16),(.leaf 10 10 14)]⟩,
   ⟨187271,[(.rotate (.split 32 (.rotate (.split 30302992 (.leaf 14 15 17) (.leaf 16 15 14))) (.rotate (.split 33554367 (.rotate (.rotate (.split 3247203 (.leaf 18 15 14) (.leaf 19 15 13)))) (.rotate (.rotate (.split 3247335 (.leaf 15 16 14) (.leaf 18 16 13)))))))),(.rotate (.rotate (.split 33554397 (.rotate (.rotate (.split 1048576 (.leaf 17 14 14) (.leaf 18 14 13)))) (.rotate (.rotate (.split 1150183 (.leaf 13 15 14) (.leaf 17 15 13))))))),(.rotate (.rotate (.split 33553373 (.leaf 13 13 17) (.leaf 14 13 16)))),(.leaf 11 16 13),(.leaf 10 15 12)]⟩,
   ⟨727671,[(.rotate (.split 34 (.leaf 17 14 16) (.rotate (.split 31457247 (.leaf 13 15 19) (.leaf 14 15 18))))),(.leaf 15 18 12),(.leaf 13 18 11),(.leaf 12 17 10),(.leaf 11 16 9)]⟩]
theorem check68 : block68.all valid = true := by decide +kernel

def block72 : List Entry :=
  [⟨652671,[(.rotate (.split 34 (.rotate (.split 32404248 (.leaf 14 16 17) (.leaf 15 16 13))) (.rotate (.split 33554367 (.rotate (.rotate (.split 3247203 (.leaf 18 14 15) (.leaf 19 14 14)))) (.rotate (.rotate (.split 3251439 (.leaf 15 15 15) (.leaf 18 15 14)))))))),(.rotate (.rotate (.split 33554397 (.rotate (.rotate (.split 34 (.leaf 17 13 15) (.leaf 18 13 14)))) (.rotate (.rotate (.split 3251439 (.leaf 14 14 15) (.leaf 17 14 13))))))),(.rotate (.rotate (.split 33554428 (.leaf 12 13 18) (.leaf 13 13 17)))),(.leaf 12 17 11),(.leaf 11 16 10)]⟩,
   ⟨640171,[(.rotate (.split 34 (.rotate (.split 32404248 (.leaf 14 16 17) (.leaf 15 16 13))) (.rotate (.split 33554367 (.rotate (.rotate (.split 3247203 (.leaf 18 14 15) (.rotate (.split 30307292 (.leaf 13 14 20) (.leaf 14 14 18)))))) (.rotate (.rotate (.split 3251439 (.leaf 15 15 15) (.leaf 18 15 14)))))))),(.rotate (.rotate (.split 33554397 (.rotate (.rotate (.split 34 (.leaf 17 13 15) (.rotate (.split 30307262 (.rotate (.rotate (.split 3247203 (.leaf 18 12 14) (.leaf 20 12 13)))) (.leaf 13 14 18)))))) (.rotate (.rotate (.split 3251439 (.leaf 14 14 15) (.leaf 17 14 13))))))),(.rotate (.rotate (.split 33554428 (.rotate (.rotate (.split 3247203 (.leaf 18 12 13) (.leaf 19 12 12)))) (.leaf 13 13 17)))),(.leaf 12 18 11),(.leaf 11 17 10)]⟩,
   ⟨2140171,[(.rotate (.rotate (.split 33554397 (.rotate (.rotate (.split 34 (.leaf 17 14 16) (.rotate (.split 30307262 (.leaf 13 15 19) (.leaf 14 15 18)))))) (.rotate (.rotate (.split 3382767 (.leaf 14 15 16) (.leaf 17 15 14))))))),(.rotate (.rotate (.split 33553372 (.rotate (.rotate (.split 34 (.leaf 17 13 15) (.rotate (.split 30308287 (.leaf 12 14 19) (.leaf 13 14 18)))))) (.rotate (.rotate (.split 3247335 (.leaf 14 14 15) (.leaf 17 14 13))))))),(.rotate (.rotate (.split 33554428 (.leaf 12 13 18) (.leaf 13 13 17)))),(.leaf 12 17 11),(.leaf 11 16 10)]⟩,
   ⟨265171,[(.rotate (.split 34 (.rotate (.split 32404248 (.leaf 14 16 17) (.leaf 15 16 13))) (.rotate (.split 33554367 (.rotate (.rotate (.split 3247203 (.leaf 18 14 15) (.rotate (.split 30307292 (.rotate (.rotate (.split 7576807 (.leaf 19 13 14) (.leaf 21 13 13)))) (.leaf 14 14 18)))))) (.rotate (.rotate (.split 3251439 (.leaf 15 15 15) (.leaf 18 15 14)))))))),(.rotate (.rotate (.split 33554397 (.rotate (.rotate (.split 34 (.leaf 17 13 15) (.rotate (.split 30307262 (.rotate (.rotate (.split 3247203 (.leaf 18 12 14) (.leaf 20 12 13)))) (.leaf 13 14 18)))))) (.rotate (.rotate (.split 3251439 (.leaf 14 14 15) (.leaf 17 14 13))))))),(.rotate (.rotate (.split 33554428 (.rotate (.rotate (.split 3247203 (.leaf 18 12 13) (.leaf 19 12 12)))) (.leaf 13 13 17)))),(.leaf 12 18 11),(.leaf 11 17 10)]⟩]
theorem check72 : block72.all valid = true := by decide +kernel

def block76 : List Entry :=
  [⟨2107171,[(.rotate (.split 1082403 (.leaf 14 18 15) (.split 3247203 (.leaf 15 18 14) (.leaf 16 18 13)))),(.rotate (.split 1048577 (.leaf 14 17 14) (.leaf 15 17 13))),(.leaf 12 13 17),(.leaf 11 12 16),(.leaf 10 11 14)]⟩,
   ⟨637171,[(.rotate (.split 35 (.leaf 17 15 15) (.rotate (.rotate (.split 32399361 (.leaf 13 19 15) (.leaf 14 19 14)))))),(.rotate (.rotate (.split 33554397 (.rotate (.rotate (.split 1048577 (.leaf 17 13 14) (.leaf 19 13 13)))) (.leaf 14 14 17)))),(.leaf 12 18 13),(.leaf 11 17 11),(.leaf 10 16 10)]⟩,
   ⟨262171,[(.rotate (.split 35 (.leaf 17 15 15) (.rotate (.split 33554367 (.rotate (.rotate (.split 3247203 (.leaf 18 14 14) (.leaf 20 14 13)))) (.leaf 15 14 18))))),(.rotate (.rotate (.split 33554397 (.rotate (.rotate (.split 1048577 (.leaf 17 13 14) (.leaf 19 13 13)))) (.leaf 14 14 17)))),(.leaf 12 18 13),(.leaf 11 17 11),(.leaf 10 16 10)]⟩,
   ⟨2124671,[(.rotate (.rotate (.split 33554397 (.rotate (.rotate (.split 35 (.leaf 17 14 15) (.leaf 19 14 14)))) (.leaf 15 15 17)))),(.rotate (.rotate (.split 33553372 (.rotate (.rotate (.split 1048577 (.leaf 17 13 14) (.leaf 19 13 13)))) (.leaf 14 14 17)))),(.leaf 12 18 13),(.leaf 11 17 11),(.leaf 10 15 10)]⟩]
theorem check76 : block76.all valid = true := by decide +kernel

end Zakharov.Actual
