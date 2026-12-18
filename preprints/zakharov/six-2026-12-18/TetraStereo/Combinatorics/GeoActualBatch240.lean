import TetraStereo.Combinatorics.GeoActualData

namespace Zakharov.Actual
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

def block240 : List Entry :=
  [⟨2199047,[(.leaf 14 19 14),(.leaf 13 19 13),(.leaf 12 18 12),(.leaf 10 17 10),(.leaf 9 15 9)]⟩,
   ⟨2136547,[(.leaf 14 18 15),(.leaf 13 18 14),(.leaf 12 17 13),(.leaf 10 16 11),(.leaf 9 14 10)]⟩,
   ⟨261547,[(.rotate (.rotate (.split 33554367 (.rotate (.rotate (.split 3146787 (.leaf 18 14 14) (.leaf 20 14 13)))) (.leaf 15 14 18)))),(.rotate (.split 35 (.leaf 17 14 13) (.leaf 19 14 12))),(.leaf 12 18 13),(.leaf 10 17 11),(.leaf 9 16 10)]⟩,
   ⟨199047,[(.rotate (.split 3146787 (.leaf 17 16 14) (.leaf 18 16 13))),(.leaf 13 17 15),(.leaf 12 17 14),(.leaf 10 15 12),(.leaf 9 15 12)]⟩]
theorem check240 : block240.all valid = true := by decide +kernel

def block244 : List Entry :=
  [⟨2436547,[(.split 4194304 (.rotate (.split 1 (.leaf 16 16 14) (.leaf 18 16 13))) (.rotate (.split 16777216 (.leaf 18 16 10) (.rotate (.split 33554367 (.leaf 15 14 18) (.leaf 16 14 17)))))),(.rotate (.rotate (.split 33554399 (.leaf 14 13 18) (.leaf 15 13 17)))),(.leaf 12 17 14),(.leaf 10 16 12),(.leaf 9 14 11)]⟩,
   ⟨2124047,[(.rotate (.rotate (.split 33554333 (.leaf 14 14 19) (.leaf 15 14 18)))),(.rotate (.split 35 (.leaf 17 14 13) (.leaf 19 14 12))),(.leaf 12 18 13),(.leaf 10 17 11),(.leaf 9 15 10)]⟩,
   ⟨249047,[(.rotate (.rotate (.split 33554367 (.rotate (.rotate (.split 3146787 (.leaf 18 14 14) (.leaf 20 14 13)))) (.leaf 15 14 18)))),(.rotate (.split 35 (.leaf 17 14 13) (.rotate (.split 33554333 (.leaf 13 12 20) (.leaf 14 12 18))))),(.rotate (.rotate (.split 33554396 (.leaf 12 12 19) (.leaf 13 12 17)))),(.leaf 10 17 11),(.leaf 9 16 10)]⟩,
   ⟨2061547,[(.split 4194304 (.rotate (.split 1 (.leaf 16 16 14) (.leaf 18 16 13))) (.rotate (.split 16777216 (.leaf 18 16 10) (.rotate (.split 33554367 (.leaf 15 14 18) (.leaf 16 14 17)))))),(.rotate (.rotate (.split 33554399 (.leaf 14 13 18) (.leaf 15 13 17)))),(.leaf 12 17 14),(.leaf 10 16 12),(.leaf 9 14 11)]⟩]
theorem check244 : block244.all valid = true := by decide +kernel

def block248 : List Entry :=
  [⟨186547,[(.rotate (.rotate (.split 33554367 (.rotate (.rotate (.split 3146787 (.leaf 18 15 14) (.split 3247203 (.leaf 18 15 13) (.leaf 20 15 12))))) (.rotate (.rotate (.split 3181671 (.leaf 15 16 14) (.leaf 18 16 13))))))),(.rotate (.split 35 (.leaf 17 15 13) (.rotate (.rotate (.split 33553304 (.leaf 11 19 15) (.leaf 12 19 14)))))),(.rotate (.rotate (.split 33553341 (.leaf 13 12 18) (.leaf 14 12 17)))),(.leaf 10 17 12),(.leaf 9 16 12)]⟩,
   ⟨946547,[(.leaf 14 18 15),(.leaf 13 18 14),(.leaf 12 17 13),(.leaf 10 16 12),(.leaf 9 14 11)]⟩,
   ⟨571547,[(.leaf 14 18 15),(.leaf 13 17 14),(.leaf 12 17 13),(.leaf 10 16 12),(.leaf 9 15 11)]⟩,
   ⟨196547,[(.leaf 14 18 15),(.leaf 13 17 14),(.leaf 12 17 13),(.leaf 10 15 12),(.leaf 9 15 11)]⟩]
theorem check248 : block248.all valid = true := by decide +kernel

def block252 : List Entry :=
  [⟨3996547,[(.leaf 14 18 14),(.leaf 13 17 13),(.leaf 12 17 12),(.leaf 10 15 10),(.leaf 9 14 9)]⟩,
   ⟨2434047,[(.leaf 14 18 15),(.leaf 13 18 14),(.leaf 12 17 13),(.leaf 10 16 11),(.leaf 9 14 10)]⟩,
   ⟨559047,[(.rotate (.rotate (.split 33552285 (.leaf 14 14 19) (.leaf 15 14 18)))),(.rotate (.split 35 (.leaf 17 14 13) (.leaf 19 14 12))),(.leaf 12 18 13),(.leaf 10 17 12),(.leaf 9 16 11)]⟩,
   ⟨2059047,[(.leaf 14 18 15),(.leaf 13 18 14),(.leaf 12 17 13),(.leaf 10 16 11),(.leaf 9 14 10)]⟩]
theorem check252 : block252.all valid = true := by decide +kernel

def block256 : List Entry :=
  [⟨496547,[(.split 4194304 (.rotate (.split 1 (.leaf 16 16 14) (.leaf 18 16 13))) (.rotate (.split 16777216 (.leaf 18 16 10) (.rotate (.split 33554367 (.leaf 15 14 18) (.leaf 16 14 17)))))),(.leaf 13 17 15),(.leaf 12 17 14),(.leaf 10 16 13),(.leaf 9 15 12)]⟩,
   ⟨184047,[(.rotate (.rotate (.split 33552285 (.rotate (.rotate (.split 3146787 (.leaf 18 14 14) (.leaf 20 14 13)))) (.leaf 15 14 18)))),(.rotate (.split 35 (.leaf 17 14 13) (.leaf 19 14 12))),(.leaf 12 18 13),(.leaf 10 17 12),(.leaf 9 16 11)]⟩,
   ⟨2046547,[(.rotate (.rotate (.split 33553309 (.leaf 14 14 19) (.leaf 15 14 18)))),(.rotate (.rotate (.split 33553372 (.leaf 13 13 19) (.leaf 14 13 17)))),(.leaf 12 18 13),(.leaf 10 17 11),(.leaf 9 15 10)]⟩,
   ⟨484047,[(.rotate (.rotate (.split 33554367 (.rotate (.rotate (.split 3146787 (.leaf 18 15 14) (.leaf 19 15 13)))) (.rotate (.rotate (.split 3181671 (.leaf 15 16 14) (.leaf 18 16 13))))))),(.rotate (.split 35 (.leaf 17 15 13) (.rotate (.rotate (.split 33553304 (.leaf 11 19 15) (.leaf 12 19 14)))))),(.rotate (.rotate (.split 33553373 (.leaf 13 12 18) (.leaf 14 12 17)))),(.leaf 10 17 13),(.leaf 9 16 12)]⟩]
theorem check256 : block256.all valid = true := by decide +kernel

def block260 : List Entry :=
  [⟨171547,[(.rotate (.rotate (.split 33552285 (.rotate (.rotate (.split 3146787 (.leaf 18 14 14) (.leaf 20 14 13)))) (.leaf 15 14 18)))),(.rotate (.split 35 (.leaf 17 14 13) (.rotate (.split 33553309 (.leaf 13 12 20) (.leaf 14 12 18))))),(.rotate (.rotate (.split 33553372 (.leaf 12 12 19) (.leaf 13 12 17)))),(.leaf 10 17 12),(.leaf 9 16 11)]⟩,
   ⟨109047,[(.rotate (.rotate (.split 33554367 (.rotate (.rotate (.split 3146787 (.leaf 18 15 14) (.rotate (.split 30307292 (.leaf 14 13 20) (.leaf 15 13 18)))))) (.rotate (.rotate (.split 3181671 (.leaf 15 16 14) (.leaf 18 16 13))))))),(.rotate (.split 35 (.leaf 17 15 13) (.rotate (.rotate (.split 33553304 (.leaf 11 19 15) (.leaf 12 19 14)))))),(.rotate (.rotate (.split 33553373 (.leaf 13 12 18) (.leaf 14 12 17)))),(.leaf 10 17 13),(.leaf 9 16 12)]⟩,
   ⟨187172,[(.rotate (.split 32 (.rotate (.split 32404248 (.rotate (.split 8974063 (.leaf 12 17 14) (.leaf 15 17 12))) (.leaf 16 15 13))) (.rotate (.split 33554367 (.rotate (.rotate (.split 3146787 (.rotate (.split 32469980 (.split 31391743 (.leaf 13 14 18) (.leaf 14 14 14)) (.leaf 15 14 14))) (.rotate (.split 33552349 (.rotate (.rotate (.split 3247203 (.leaf 18 14 13) (.rotate (.split 30309374 (.leaf 13 12 20) (.leaf 14 12 18)))))) (.rotate (.rotate (.split 3247203 (.leaf 15 15 13) (.leaf 18 15 12))))))))) (.rotate (.rotate (.split 3181671 (.leaf 15 16 14) (.rotate (.rotate (.split 33554396 (.split 33518387 (.leaf 11 18 16) (.leaf 12 18 13)) (.leaf 13 18 11))))))))))),(.rotate (.split 35 (.rotate (.split 33518488 (.leaf 13 13 17) (.leaf 14 13 12))) (.rotate (.rotate (.split 33553304 (.rotate (.rotate (.split 33553309 (.leaf 13 11 19) (.leaf 14 11 18)))) (.rotate (.rotate (.split 30308351 (.leaf 12 12 19) (.leaf 13 12 18))))))))),(.rotate (.rotate (.split 33553405 (.rotate (.rotate (.split 1048576 (.rotate (.split 32473054 (.leaf 12 12 17) (.leaf 13 12 13))) (.rotate (.split 33554398 (.rotate (.rotate (.split 1084515 (.leaf 17 12 11) (.leaf 19 12 10)))) (.leaf 13 11 17)))))) (.rotate (.rotate (.split 1048611 (.leaf 13 14 12) (.split 1084515 (.leaf 13 14 11) (.leaf 17 14 10)))))))),(.leaf 10 17 12),(.leaf 9 16 11)]⟩,
   ⟨741947,[(.rotate (.split 2146 (.leaf 17 15 15) (.split 3247203 (.leaf 17 15 14) (.leaf 19 15 13)))),(.rotate (.split 1122 (.leaf 17 14 14) (.leaf 18 14 13))),(.leaf 13 18 12),(.leaf 12 17 11),(.leaf 11 16 10)]⟩]
theorem check260 : block260.all valid = true := by decide +kernel

def block264 : List Entry :=
  [⟨666947,[(.rotate (.split 2146 (.leaf 17 15 15) (.split 3247203 (.leaf 17 15 14) (.leaf 19 15 13)))),(.rotate (.split 1122 (.rotate (.split 33518336 (.leaf 14 14 17) (.leaf 15 14 13))) (.split 3247203 (.leaf 17 15 13) (.leaf 18 15 12)))),(.rotate (.split 1059 (.leaf 16 13 13) (.leaf 18 13 12))),(.leaf 12 17 12),(.leaf 11 16 11)]⟩,
   ⟨591947,[(.rotate (.split 2146 (.rotate (.split 30302208 (.rotate (.split 10088447 (.leaf 14 17 16) (.leaf 15 17 15))) (.leaf 17 15 15))) (.split 3247203 (.rotate (.split 17593112 (.leaf 16 14 17) (.leaf 17 14 16))) (.split 7576807 (.rotate (.split 32471900 (.leaf 16 13 18) (.leaf 17 13 17))) (.rotate (.rotate (.split 30162945 (.leaf 11 19 17) (.leaf 12 19 16)))))))),(.rotate (.split 1122 (.rotate (.split 8388608 (.rotate (.split 1127 (.leaf 12 17 15) (.leaf 14 17 12))) (.leaf 15 14 16))) (.split 3247203 (.leaf 17 15 13) (.leaf 18 15 12)))),(.rotate (.split 1059 (.rotate (.split 32469760 (.leaf 14 13 16) (.leaf 15 13 13))) (.rotate (.rotate (.split 32439192 (.rotate (.rotate (.split 33554427 (.leaf 14 11 18) (.leaf 15 11 17)))) (.rotate (.split 1150051 (.leaf 17 14 12) (.leaf 18 14 11)))))))),(.rotate (.split 3 (.leaf 16 13 12) (.leaf 17 13 11))),(.leaf 11 16 12)]⟩,
   ⟨664447,[(.rotate (.split 2146 (.leaf 17 15 15) (.split 3247203 (.leaf 17 15 14) (.leaf 19 15 13)))),(.rotate (.split 1122 (.leaf 17 14 14) (.leaf 18 14 13))),(.rotate (.split 1059 (.leaf 16 13 13) (.leaf 18 13 12))),(.leaf 12 17 11),(.leaf 11 16 10)]⟩,
   ⟨589447,[(.rotate (.split 2146 (.rotate (.split 32469784 (.leaf 15 15 17) (.leaf 16 15 14))) (.split 3247203 (.leaf 17 16 14) (.rotate (.split 33554367 (.leaf 15 13 19) (.leaf 16 13 18)))))),(.rotate (.split 1122 (.rotate (.split 33518360 (.leaf 14 14 17) (.leaf 15 14 13))) (.split 3247203 (.leaf 17 15 13) (.leaf 18 15 12)))),(.rotate (.split 1059 (.leaf 16 14 13) (.rotate (.split 33553341 (.leaf 13 12 18) (.leaf 14 12 17))))),(.leaf 12 17 12),(.leaf 11 16 12)]⟩]
theorem check264 : block264.all valid = true := by decide +kernel

def block268 : List Entry :=
  [⟨276947,[(.rotate (.split 2146 (.leaf 17 15 15) (.split 3247203 (.leaf 17 15 14) (.rotate (.split 33554367 (.leaf 14 13 20) (.leaf 15 13 18)))))),(.rotate (.split 1122 (.leaf 17 14 14) (.split 3247203 (.leaf 17 14 13) (.leaf 19 14 12)))),(.rotate (.split 1059 (.leaf 16 13 13) (.leaf 18 13 12))),(.leaf 12 18 11),(.leaf 11 17 10)]⟩,
   ⟨576947,[(.rotate (.rotate (.split 33554367 (.rotate (.rotate (.split 2146 (.rotate (.split 25977688 (.leaf 14 15 18) (.leaf 15 15 16))) (.split 3247203 (.leaf 18 15 14) (.rotate (.split 25977688 (.leaf 14 13 20) (.leaf 15 13 19))))))) (.rotate (.rotate (.split 1150183 (.leaf 14 16 15) (.rotate (.rotate (.split 33553304 (.leaf 13 18 16) (.leaf 14 18 12)))))))))),(.rotate (.rotate (.split 33554367 (.rotate (.rotate (.split 1122 (.rotate (.split 25977688 (.leaf 13 14 18) (.leaf 14 14 16))) (.split 3247203 (.leaf 18 14 13) (.rotate (.split 25977688 (.leaf 13 12 20) (.leaf 14 12 19))))))) (.rotate (.rotate (.split 35943 (.leaf 13 15 14) (.rotate (.rotate (.split 33554396 (.leaf 12 18 15) (.leaf 13 18 11)))))))))),(.rotate (.split 1059 (.rotate (.split 33553304 (.leaf 13 13 17) (.leaf 14 13 12))) (.rotate (.split 33553341 (.rotate (.rotate (.split 1150051 (.leaf 18 13 12) (.leaf 19 13 11)))) (.rotate (.rotate (.split 1150051 (.leaf 14 14 12) (.leaf 18 14 11)))))))),(.rotate (.rotate (.split 32400152 (.leaf 11 12 18) (.leaf 12 12 17)))),(.rotate (.rotate (.split 33554429 (.leaf 11 11 17) (.leaf 12 11 16))))]⟩,
   ⟨586947,[(.rotate (.split 2146 (.leaf 17 15 15) (.split 3247203 (.leaf 17 15 14) (.leaf 19 15 13)))),(.rotate (.split 1122 (.leaf 17 14 14) (.leaf 18 14 13))),(.rotate (.split 1059 (.leaf 16 13 13) (.leaf 18 13 12))),(.leaf 12 17 12),(.leaf 11 16 11)]⟩,
   ⟨574447,[(.rotate (.rotate (.split 33552285 (.rotate (.rotate (.split 2146 (.leaf 18 14 15) (.rotate (.split 30309374 (.leaf 13 14 20) (.leaf 14 14 18)))))) (.rotate (.rotate (.split 1084519 (.leaf 14 15 15) (.leaf 18 15 14))))))),(.rotate (.rotate (.split 33553309 (.rotate (.rotate (.split 1122 (.leaf 18 13 14) (.rotate (.split 30308350 (.leaf 12 13 20) (.leaf 13 13 18)))))) (.rotate (.rotate (.split 35943 (.leaf 13 14 14) (.leaf 18 14 13))))))),(.rotate (.rotate (.split 33553372 (.rotate (.rotate (.split 1059 (.leaf 17 12 13) (.leaf 19 12 12)))) (.leaf 13 13 17)))),(.rotate (.rotate (.split 33554428 (.leaf 11 12 18) (.leaf 12 12 17)))),(.leaf 11 17 11)]⟩]
theorem check268 : block268.all valid = true := by decide +kernel

def block272 : List Entry :=
  [⟨499447,[(.rotate (.rotate (.split 33554367 (.rotate (.rotate (.split 2146 (.rotate (.split 30307288 (.leaf 14 15 18) (.leaf 15 15 15))) (.rotate (.split 30307292 (.rotate (.rotate (.split 3247203 (.leaf 18 14 14) (.leaf 20 14 13)))) (.leaf 15 14 18)))))) (.rotate (.rotate (.split 1150183 (.leaf 14 16 15) (.rotate (.rotate (.split 33553304 (.leaf 13 18 16) (.leaf 14 18 12)))))))))),(.rotate (.rotate (.split 33553309 (.rotate (.rotate (.split 1122 (.rotate (.split 30308346 (.leaf 13 14 18) (.leaf 14 14 15))) (.rotate (.split 30308350 (.rotate (.rotate (.split 3247203 (.leaf 18 13 13) (.leaf 20 13 12)))) (.leaf 14 13 18)))))) (.rotate (.rotate (.split 35943 (.leaf 13 15 14) (.rotate (.rotate (.split 33554396 (.leaf 12 18 15) (.leaf 13 18 11)))))))))),(.rotate (.rotate (.split 33553373 (.rotate (.rotate (.split 1059 (.leaf 17 13 13) (.rotate (.split 30308286 (.leaf 12 12 19) (.leaf 13 12 18)))))) (.rotate (.rotate (.split 1123 (.leaf 12 14 13) (.leaf 17 14 12))))))),(.rotate (.rotate (.split 33554429 (.rotate (.rotate (.split 3 (.leaf 17 12 12) (.leaf 18 12 11)))) (.rotate (.rotate (.split 1123 (.leaf 11 13 12) (.leaf 17 13 11))))))),(.rotate (.rotate (.split 33554429 (.leaf 11 11 17) (.leaf 12 11 16))))]⟩,
   ⟨186947,[(.rotate (.rotate (.split 33552285 (.rotate (.rotate (.split 2146 (.leaf 18 14 15) (.rotate (.split 30309374 (.rotate (.rotate (.split 3247203 (.leaf 18 13 14) (.leaf 21 13 13)))) (.leaf 14 14 18)))))) (.rotate (.rotate (.split 1084519 (.leaf 14 15 15) (.leaf 18 15 14))))))),(.rotate (.rotate (.split 33553309 (.rotate (.rotate (.split 1122 (.leaf 18 13 14) (.rotate (.split 30308350 (.rotate (.rotate (.split 3247203 (.leaf 18 12 13) (.leaf 21 12 12)))) (.leaf 13 13 18)))))) (.rotate (.rotate (.split 35943 (.leaf 13 14 14) (.leaf 18 14 13))))))),(.rotate (.rotate (.split 33553372 (.rotate (.rotate (.split 1059 (.leaf 17 12 13) (.rotate (.split 32405439 (.leaf 11 12 20) (.leaf 12 12 18)))))) (.leaf 13 13 17)))),(.rotate (.rotate (.split 33554428 (.rotate (.rotate (.split 3 (.leaf 17 11 12) (.leaf 19 11 11)))) (.leaf 12 12 17)))),(.rotate (.rotate (.split 33554428 (.leaf 10 11 18) (.leaf 11 11 17))))]⟩,
   ⟨577572,[(.rotate (.rotate (.split 33554367 (.rotate (.rotate (.split 64 (.rotate (.split 33518552 (.rotate (.split 36095 (.leaf 13 18 14) (.rotate (.rotate (.split 33554303 (.split 32435959 (.leaf 11 16 18) (.leaf 12 16 14)) (.leaf 13 16 13)))))) (.leaf 15 16 13))) (.rotate (.split 33552349 (.rotate (.rotate (.split 2146 (.rotate (.split 30309374 (.split 29224827 (.leaf 12 15 18) (.leaf 13 15 16)) (.leaf 14 15 15))) (.rotate (.split 30309374 (.rotate (.rotate (.split 3247203 (.leaf 18 13 14) (.rotate (.split 29224827 (.leaf 12 13 20) (.leaf 13 13 19)))))) (.rotate (.rotate (.split 3247203 (.leaf 14 14 14) (.leaf 18 14 13))))))))) (.rotate (.rotate (.split 3181671 (.leaf 14 15 15) (.split 3247207 (.leaf 15 15 14) (.split 7576807 (.leaf 16 15 13) (.leaf 18 15 12))))))))))) (.rotate (.rotate (.split 1150183 (.split 32440319 (.leaf 13 16 16) (.leaf 14 16 14)) (.rotate (.rotate (.split 33553304 (.rotate (.split 1154279 (.leaf 14 16 13) (.split 3390959 (.leaf 15 16 12) (.leaf 18 16 11)))) (.leaf 14 18 12)))))))))),(.rotate (.rotate (.split 33553309 (.rotate (.rotate (.split 1122 (.rotate (.split 30308350 (.split 29224827 (.leaf 11 14 18) (.leaf 12 14 16)) (.leaf 13 14 15))) (.rotate (.split 30308350 (.rotate (.rotate (.split 3247203 (.leaf 18 12 13) (.rotate (.split 29224827 (.leaf 11 12 20) (.leaf 12 12 19)))))) (.rotate (.rotate (.split 3247203 (.leaf 15 13 13) (.leaf 18 13 12))))))))) (.rotate (.rotate (.split 35943 (.leaf 13 14 14) (.rotate (.rotate (.split 33554396 (.rotate (.split 1154279 (.leaf 14 14 12) (.leaf 18 14 11))) (.leaf 13 18 11)))))))))),(.rotate (.rotate (.split 33553405 (.rotate (.rotate (.split 1026 (.rotate (.split 33554398 (.split 32405439 (.split 31321979 (.leaf 10 14 17) (.leaf 11 14 15)) (.leaf 12 14 14)) (.leaf 13 14 11))) (.rotate (.split 33554398 (.rotate (.rotate (.split 1059 (.rotate (.split 32405439 (.leaf 11 13 17) (.leaf 12 13 13))) (.rotate (.split 32405439 (.rotate (.rotate (.split 1150051 (.leaf 18 11 12) (.rotate (.split 31321979 (.leaf 10 11 20) (.leaf 11 11 18)))))) (.rotate (.rotate (.split 1150051 (.leaf 15 12 12) (.leaf 18 12 11))))))))) (.rotate (.rotate (.split 35943 (.leaf 12 13 13) (.split 1150055 (.leaf 13 13 12) (.leaf 17 13 11)))))))))) (.rotate (.rotate (.split 1123 (.leaf 12 14 14) (.rotate (.rotate (.split 33553884 (.rotate (.split 36071 (.leaf 13 14 11) (.leaf 17 14 10))) (.leaf 12 17 11)))))))))),(.rotate (.rotate (.split 33554428 (.rotate (.rotate (.split 3 (.rotate (.split 33518495 (.leaf 10 12 17) (.leaf 11 12 12))) (.rotate (.split 33518495 (.rotate (.rotate (.split 35939 (.leaf 17 10 11) (.leaf 19 10 10)))) (.leaf 11 11 17)))))) (.rotate (.rotate (.split 1123 (.leaf 11 12 12) (.split 35939 (.leaf 12 12 11) (.leaf 17 12 10)))))))),(.rotate (.rotate (.split 33554428 (.rotate (.rotate (.split 3 (.leaf 16 10 11) (.rotate (.split 33553311 (.leaf 9 10 18) (.leaf 10 10 16)))))) (.rotate (.rotate (.split 35 (.leaf 10 11 11) (.leaf 16 11 10)))))))]⟩,
   ⟨109203,[(.rotate (.rotate (.split 33551261 (.leaf 14 14 19) (.leaf 15 14 18)))),(.leaf 12 18 14),(.leaf 11 17 13),(.leaf 10 16 12),(.leaf 9 15 11)]⟩]
theorem check272 : block272.all valid = true := by decide +kernel

def block276 : List Entry :=
  [⟨109283,[(.leaf 14 18 15),(.leaf 12 17 14),(.leaf 11 16 13),(.leaf 10 15 12),(.leaf 9 13 11)]⟩,
   ⟨952183,[(.rotate (.rotate (.split 33552319 (.leaf 14 15 18) (.leaf 15 15 17)))),(.leaf 13 18 14),(.leaf 13 17 13),(.leaf 11 16 12),(.leaf 10 14 10)]⟩,
   ⟨499583,[(.rotate (.rotate (.split 33551261 (.split 30310398 (.leaf 13 15 19) (.leaf 14 15 18)) (.rotate (.rotate (.split 5278959 (.leaf 16 15 15) (.leaf 18 15 14))))))),(.split 1048576 (.rotate (.split 16777216 .stop (.rotate (.split 33554367 (.leaf 13 14 18) (.leaf 14 14 17))))) (.leaf 13 18 14)),(.leaf 12 18 13),(.leaf 11 17 12),(.leaf 10 16 11)]⟩,
   ⟨2448983,[(.leaf 14 18 15),(.leaf 12 17 14),(.leaf 11 17 13),(.leaf 10 16 11),(.leaf 9 14 10)]⟩]
theorem check276 : block276.all valid = true := by decide +kernel

def block280 : List Entry :=
  [⟨496483,[(.rotate (.rotate (.split 33551261 (.leaf 14 14 19) (.leaf 15 14 18)))),(.leaf 12 18 14),(.leaf 11 18 13),(.leaf 10 17 12),(.leaf 9 16 11)]⟩,
   ⟨108983,[(.rotate (.rotate (.split 33551261 (.split 30310398 (.rotate (.rotate (.split 6422624 (.leaf 19 13 14) (.leaf 21 13 13)))) (.leaf 14 14 18)) (.leaf 15 14 18)))),(.rotate (.rotate (.split 33553309 (.leaf 13 12 20) (.leaf 14 12 18)))),(.leaf 11 19 13),(.leaf 10 18 12),(.leaf 9 17 11)]⟩,
   ⟨1030163,[(.rotate (.rotate (.split 31457181 (.rotate (.rotate (.split 4 (.leaf 18 13 16) (.leaf 19 13 15)))) (.leaf 14 16 17)))),(.rotate (.rotate (.split 33553308 (.leaf 12 15 18) (.leaf 13 15 17)))),(.leaf 13 18 12),(.leaf 12 17 10),(.leaf 11 16 9)]⟩,
   ⟨1027163,[(.leaf 15 18 14),(.leaf 14 18 13),(.leaf 13 17 12),(.leaf 11 16 10),(.leaf 10 14 9)]⟩]
theorem check280 : block280.all valid = true := by decide +kernel

def block284 : List Entry :=
  [⟨952163,[(.rotate (.rotate (.split 33552319 (.leaf 14 15 18) (.leaf 15 15 17)))),(.rotate (.rotate (.split 33553309 (.leaf 13 14 18) (.leaf 14 14 17)))),(.leaf 13 17 13),(.leaf 11 16 12),(.leaf 10 14 10)]⟩,
   ⟨264663,[(.rotate (.rotate (.split 31457181 (.rotate (.rotate (.split 36 (.leaf 18 13 15) (.leaf 20 13 14)))) (.leaf 14 15 18)))),(.rotate (.split 34 (.leaf 17 13 14) (.leaf 19 13 13))),(.leaf 13 18 12),(.leaf 11 17 10),(.leaf 10 16 9)]⟩,
   ⟨2437163,[(.leaf 15 18 14),(.leaf 14 18 13),(.leaf 13 17 12),(.leaf 11 16 10),(.leaf 10 14 9)]⟩,
   ⟨2062163,[(.leaf 15 18 14),(.leaf 14 18 13),(.leaf 13 17 12),(.leaf 11 16 10),(.leaf 10 14 9)]⟩]
theorem check284 : block284.all valid = true := by decide +kernel

def block288 : List Entry :=
  [⟨1027063,[(.rotate (.rotate (.split 31457181 (.leaf 13 15 19) (.leaf 14 15 17)))),(.leaf 14 18 13),(.leaf 13 18 12),(.leaf 11 17 10),(.leaf 10 16 9)]⟩,
   ⟨964563,[(.rotate (.rotate (.split 33552319 (.leaf 14 15 18) (.leaf 15 15 17)))),(.leaf 14 17 14),(.leaf 13 16 13),(.leaf 11 15 12),(.leaf 10 15 10)]⟩,
   ⟨952063,[(.rotate (.rotate (.split 33552319 (.rotate (.rotate (.split 68 (.leaf 18 14 15) (.leaf 19 14 14)))) (.leaf 15 15 17)))),(.rotate (.rotate (.split 33553309 (.leaf 13 14 18) (.leaf 14 14 17)))),(.rotate (.rotate (.split 33553309 (.leaf 12 13 18) (.leaf 13 13 17)))),(.leaf 11 17 12),(.leaf 10 16 10)]⟩,
   ⟨577063,[(.rotate (.rotate (.split 33552319 (.rotate (.rotate (.split 68 (.leaf 18 14 15) (.leaf 19 14 14)))) (.rotate (.rotate (.split 1084655 (.leaf 14 15 15) (.leaf 18 15 14))))))),(.split 2097152 (.rotate (.rotate (.split 33554397 (.leaf 13 14 18) (.leaf 14 14 17)))) (.rotate (.split 16777216 (.leaf 18 14 10) (.rotate (.split 33553343 (.leaf 13 14 18) (.leaf 14 14 17)))))),(.rotate (.rotate (.split 33553309 (.leaf 12 13 18) (.leaf 13 13 17)))),(.leaf 11 17 12),(.leaf 10 16 10)]⟩]
theorem check288 : block288.all valid = true := by decide +kernel

def block292 : List Entry :=
  [⟨2449563,[(.leaf 15 18 14),(.leaf 14 17 13),(.leaf 13 17 12),(.leaf 11 16 10),(.leaf 10 14 9)]⟩,
   ⟨2062063,[(.rotate (.rotate (.split 31456156 (.leaf 13 15 19) (.leaf 14 15 18)))),(.rotate (.rotate (.split 33553308 (.leaf 12 14 19) (.leaf 13 14 18)))),(.leaf 13 18 12),(.leaf 11 17 10),(.leaf 10 16 9)]⟩,
   ⟨499563,[(.rotate (.rotate (.split 33551261 (.rotate (.rotate (.split 68 (.leaf 18 14 15) (.leaf 19 14 14)))) (.rotate (.rotate (.split 1084655 (.leaf 14 15 15) (.leaf 18 15 14))))))),(.split 2097152 (.rotate (.rotate (.split 33554397 (.leaf 13 14 18) (.leaf 14 14 17)))) (.rotate (.split 16777216 (.leaf 18 14 10) (.rotate (.split 33553341 (.leaf 13 14 18) (.leaf 14 14 17)))))),(.rotate (.rotate (.split 33553309 (.leaf 12 13 18) (.leaf 13 13 17)))),(.leaf 11 17 12),(.leaf 10 16 11)]⟩,
   ⟨1026563,[(.leaf 14 18 15),(.leaf 13 18 14),(.leaf 11 17 13),(.leaf 10 16 11),(.leaf 9 14 10)]⟩]
theorem check292 : block292.all valid = true := by decide +kernel

def block296 : List Entry :=
  [⟨949063,[(.leaf 14 18 15),(.leaf 13 18 14),(.leaf 11 17 13),(.leaf 10 16 12),(.leaf 9 14 10)]⟩,
   ⟨199063,[(.leaf 14 18 15),(.leaf 13 17 14),(.leaf 11 17 13),(.leaf 10 15 12),(.leaf 9 15 10)]⟩,
   ⟨2436563,[(.leaf 14 18 15),(.leaf 13 18 14),(.leaf 11 17 13),(.leaf 10 16 11),(.leaf 9 14 10)]⟩,
   ⟨561563,[(.rotate (.rotate (.split 33552319 (.leaf 14 14 19) (.leaf 15 14 18)))),(.rotate (.split 35 (.leaf 17 14 13) (.leaf 19 14 12))),(.leaf 11 18 13),(.leaf 10 17 12),(.leaf 9 16 10)]⟩]
theorem check296 : block296.all valid = true := by decide +kernel

def block300 : List Entry :=
  [⟨2061563,[(.leaf 14 18 15),(.leaf 13 18 14),(.leaf 11 17 13),(.leaf 10 16 11),(.leaf 9 14 10)]⟩,
   ⟨186563,[(.rotate (.rotate (.split 33552319 (.rotate (.rotate (.split 6291558 (.leaf 19 14 14) (.leaf 20 14 13)))) (.leaf 15 14 18)))),(.rotate (.split 35 (.leaf 17 14 13) (.leaf 19 14 12))),(.leaf 11 18 13),(.leaf 10 17 12),(.leaf 9 16 10)]⟩,
   ⟨496563,[(.leaf 14 18 15),(.leaf 13 17 14),(.leaf 11 17 13),(.leaf 10 16 12),(.leaf 9 15 11)]⟩,
   ⟨2046563,[(.leaf 14 19 14),(.leaf 13 19 13),(.leaf 11 18 12),(.leaf 10 17 10),(.leaf 9 15 9)]⟩]
theorem check300 : block300.all valid = true := by decide +kernel

def block304 : List Entry :=
  [⟨484063,[(.rotate (.rotate (.split 33551261 (.leaf 14 14 19) (.leaf 15 14 18)))),(.rotate (.split 35 (.leaf 17 14 13) (.leaf 19 14 12))),(.leaf 11 18 13),(.leaf 10 17 12),(.leaf 9 16 11)]⟩,
   ⟨109063,[(.rotate (.rotate (.split 33551261 (.split 30310398 (.leaf 13 14 20) (.leaf 14 14 18)) (.leaf 15 14 18)))),(.rotate (.split 35 (.leaf 17 14 13) (.leaf 19 14 12))),(.leaf 11 18 13),(.leaf 10 17 12),(.leaf 9 16 11)]⟩,
   ⟨499463,[(.rotate (.rotate (.split 33551261 (.rotate (.rotate (.split 68 (.leaf 18 14 15) (.rotate (.split 30310398 (.leaf 13 14 20) (.leaf 14 14 18)))))) (.rotate (.rotate (.split 1084655 (.leaf 14 15 15) (.leaf 18 15 14))))))),(.rotate (.rotate (.split 33553309 (.rotate (.rotate (.split 102 (.leaf 18 13 14) (.rotate (.split 30308350 (.leaf 12 13 20) (.leaf 13 13 18)))))) (.rotate (.rotate (.split 36079 (.leaf 13 14 14) (.leaf 18 14 13))))))),(.rotate (.rotate (.split 33553309 (.rotate (.rotate (.split 64 (.leaf 18 12 13) (.leaf 19 12 12)))) (.rotate (.rotate (.split 1127 (.leaf 12 13 13) (.leaf 18 13 12))))))),(.leaf 11 18 12),(.leaf 10 17 11)]⟩,
   ⟨1042643,[(.rotate (.rotate (.split 31457181 (.leaf 13 16 18) (.leaf 14 16 17)))),(.leaf 15 17 13),(.leaf 13 16 12),(.leaf 12 15 10),(.leaf 11 15 9)]⟩]
theorem check304 : block304.all valid = true := by decide +kernel

def block308 : List Entry :=
  [⟨655143,[(.rotate (.rotate (.split 31457181 (.rotate (.rotate (.split 64 (.leaf 18 13 16) (.leaf 19 13 15)))) (.rotate (.rotate (.split 3382375 (.leaf 15 14 16) (.leaf 18 14 15))))))),(.split 2097152 (.rotate (.rotate (.split 33554430 (.leaf 12 15 18) (.leaf 13 15 16)))) (.leaf 14 18 13)),(.leaf 13 18 12),(.leaf 12 17 10),(.leaf 11 16 9)]⟩,
   ⟨2684643,[(.leaf 15 17 15),(.leaf 14 16 14),(.leaf 13 15 13),(.leaf 11 15 11),(.leaf 10 13 10)]⟩,
   ⟨2529643,[(.leaf 15 17 15),(.leaf 14 16 14),(.leaf 13 15 13),(.leaf 11 15 11),(.leaf 10 13 10)]⟩,
   ⟨654643,[(.split 2097152 (.rotate (.split 16777216 .stop (.rotate (.split 33554363 (.leaf 14 15 18) (.leaf 15 15 17))))) (.leaf 15 18 14)),(.leaf 14 17 14),(.leaf 13 17 13),(.leaf 11 16 11),(.leaf 10 15 10)]⟩]
theorem check308 : block308.all valid = true := by decide +kernel

def block312 : List Entry :=
  [⟨639643,[(.rotate (.rotate (.split 31457181 (.leaf 13 15 19) (.leaf 14 15 18)))),(.rotate (.rotate (.split 33553308 (.leaf 12 14 19) (.leaf 13 14 18)))),(.leaf 13 18 12),(.leaf 11 17 10),(.leaf 10 16 9)]⟩,
   ⟨2452143,[(.leaf 15 17 15),(.leaf 14 16 14),(.leaf 13 15 13),(.leaf 11 15 11),(.leaf 10 13 10)]⟩,
   ⟨577143,[(.split 2097152 (.rotate (.split 16777216 .stop (.rotate (.split 33554367 (.leaf 14 15 18) (.leaf 15 15 17))))) (.rotate (.split 16777216 (.leaf 18 15 12) (.rotate (.split 2048 (.rotate (.rotate (.split 19959015 (.leaf 14 15 15) (.leaf 18 15 14)))) (.split 33554367 (.leaf 14 15 18) (.leaf 15 15 17))))))),(.leaf 14 17 14),(.leaf 13 17 13),(.leaf 11 16 12),(.leaf 10 15 10)]⟩,
   ⟨2437143,[(.leaf 15 18 14),(.leaf 14 18 13),(.leaf 13 17 12),(.leaf 11 16 10),(.leaf 10 14 9)]⟩]
theorem check312 : block312.all valid = true := by decide +kernel

def block316 : List Entry :=
  [⟨499643,[(.split 2097152 (.rotate (.split 16777216 .stop (.rotate (.split 33554367 (.leaf 14 15 18) (.leaf 15 15 17))))) (.rotate (.split 16777216 (.leaf 18 15 12) (.rotate (.split 2048 (.rotate (.rotate (.split 19959015 (.leaf 14 15 15) (.leaf 18 15 14)))) (.split 33553309 (.leaf 14 15 18) (.leaf 15 15 17))))))),(.leaf 14 17 14),(.leaf 13 17 13),(.leaf 11 16 12),(.leaf 10 15 11)]⟩,
   ⟨201643,[(.leaf 14 17 16),(.leaf 12 16 15),(.leaf 11 15 13),(.leaf 10 15 13),(.leaf 9 13 11)]⟩,
   ⟨199143,[(.leaf 14 17 15),(.leaf 12 16 14),(.leaf 11 15 13),(.leaf 10 15 12),(.leaf 9 13 10)]⟩,
   ⟨186643,[(.rotate (.rotate (.split 33552319 (.leaf 14 14 19) (.leaf 15 14 18)))),(.leaf 12 18 14),(.leaf 11 17 13),(.leaf 10 16 12),(.leaf 9 15 10)]⟩]
theorem check316 : block316.all valid = true := by decide +kernel

end Zakharov.Actual
