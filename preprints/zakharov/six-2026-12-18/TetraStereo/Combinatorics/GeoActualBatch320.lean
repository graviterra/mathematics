import TetraStereo.Combinatorics.GeoActualData

namespace Zakharov.Actual
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

def block320 : List Entry :=
  [⟨109143,[(.rotate (.rotate (.split 33551261 (.leaf 14 14 19) (.leaf 15 14 18)))),(.leaf 12 18 14),(.leaf 11 17 13),(.leaf 10 16 12),(.leaf 9 15 11)]⟩,
   ⟨654543,[(.rotate (.rotate (.split 33554363 (.rotate (.rotate (.split 1122 (.leaf 18 14 15) (.leaf 19 14 14)))) (.rotate (.rotate (.split 1154287 (.leaf 14 15 15) (.leaf 18 15 14))))))),(.split 2097152 (.rotate (.rotate (.split 33554397 (.leaf 13 14 18) (.leaf 14 14 17)))) (.rotate (.split 16777216 (.leaf 18 14 10) (.rotate (.split 33554363 (.leaf 13 14 18) (.leaf 14 14 17)))))),(.rotate (.rotate (.split 33554367 (.leaf 12 13 18) (.leaf 13 13 17)))),(.leaf 11 17 11),(.leaf 10 16 10)]⟩,
   ⟨2154543,[(.rotate (.split 1122 (.leaf 17 15 15) (.leaf 18 15 14))),(.rotate (.rotate (.split 33554329 (.leaf 13 14 18) (.leaf 14 14 17)))),(.leaf 13 17 13),(.leaf 11 16 11),(.leaf 10 15 10)]⟩,
   ⟨279543,[(.rotate (.split 1122 (.leaf 17 15 15) (.rotate (.split 33554363 (.leaf 14 14 19) (.leaf 15 14 18))))),(.rotate (.split 1122 (.leaf 17 14 14) (.leaf 18 14 13))),(.rotate (.rotate (.split 33554367 (.leaf 12 13 18) (.leaf 13 13 17)))),(.leaf 11 17 11),(.leaf 10 16 10)]⟩]
theorem check320 : block320.all valid = true := by decide +kernel

def block324 : List Entry :=
  [⟨1027043,[(.rotate (.rotate (.split 31457181 (.leaf 13 15 19) (.leaf 14 15 17)))),(.leaf 14 18 13),(.leaf 13 18 12),(.leaf 11 17 10),(.leaf 10 16 9)]⟩,
   ⟨964543,[(.rotate (.rotate (.split 33552319 (.leaf 14 15 18) (.leaf 15 15 17)))),(.leaf 14 17 14),(.leaf 13 16 13),(.leaf 11 15 12),(.leaf 10 15 10)]⟩,
   ⟨652043,[(.rotate (.rotate (.split 31457181 (.leaf 13 15 19) (.leaf 14 15 18)))),(.leaf 14 18 13),(.leaf 13 18 12),(.leaf 11 17 10),(.leaf 10 16 9)]⟩,
   ⟨639543,[(.rotate (.rotate (.split 31457181 (.rotate (.rotate (.split 1122 (.leaf 18 13 15) (.leaf 20 13 14)))) (.leaf 14 15 18)))),(.rotate (.rotate (.split 33553308 (.rotate (.rotate (.split 1122 (.leaf 18 12 14) (.leaf 20 12 13)))) (.leaf 13 14 18)))),(.rotate (.rotate (.split 33554397 (.leaf 11 13 19) (.leaf 12 13 17)))),(.leaf 11 18 10),(.leaf 10 17 9)]⟩]
theorem check324 : block324.all valid = true := by decide +kernel

def block328 : List Entry :=
  [⟨2452043,[(.split 2097152 (.rotate (.split 16777216 .stop (.rotate (.split 33554367 (.leaf 14 15 18) (.leaf 15 15 17))))) (.rotate (.split 16777216 (.leaf 18 15 12) (.rotate (.split 33553309 (.leaf 14 15 18) (.leaf 15 15 17)))))),(.leaf 14 17 14),(.leaf 13 17 13),(.leaf 11 16 11),(.leaf 10 14 10)]⟩,
   ⟨577043,[(.rotate (.rotate (.split 33552319 (.rotate (.rotate (.split 1122 (.leaf 18 14 15) (.leaf 19 14 14)))) (.rotate (.rotate (.split 1084647 (.leaf 14 15 15) (.leaf 18 15 14))))))),(.split 2097152 (.rotate (.rotate (.split 33554397 (.leaf 13 14 18) (.leaf 14 14 17)))) (.rotate (.split 16777216 (.leaf 18 14 10) (.rotate (.split 33553343 (.leaf 13 14 18) (.leaf 14 14 17)))))),(.rotate (.rotate (.split 33553309 (.leaf 12 13 18) (.leaf 13 13 17)))),(.leaf 11 17 12),(.leaf 10 16 10)]⟩,
   ⟨264543,[(.rotate (.rotate (.split 31457181 (.rotate (.rotate (.split 1122 (.leaf 18 13 15) (.rotate (.split 32269178 (.leaf 12 14 21) (.leaf 13 14 19)))))) (.leaf 14 15 18)))),(.rotate (.rotate (.split 33553308 (.rotate (.rotate (.split 1122 (.leaf 18 12 14) (.leaf 20 12 13)))) (.leaf 13 14 18)))),(.rotate (.rotate (.split 33554397 (.leaf 11 13 19) (.leaf 12 13 17)))),(.leaf 11 18 10),(.leaf 10 17 9)]⟩,
   ⟨2062043,[(.rotate (.rotate (.split 31456156 (.leaf 13 15 19) (.leaf 14 15 18)))),(.rotate (.rotate (.split 33553308 (.leaf 12 14 19) (.leaf 13 14 18)))),(.leaf 13 18 12),(.leaf 11 17 10),(.leaf 10 16 9)]⟩]
theorem check328 : block328.all valid = true := by decide +kernel

def block332 : List Entry :=
  [⟨499543,[(.rotate (.rotate (.split 33551261 (.rotate (.rotate (.split 1122 (.leaf 18 14 15) (.leaf 19 14 14)))) (.rotate (.rotate (.split 1084647 (.leaf 14 15 15) (.leaf 18 15 14))))))),(.split 2097152 (.rotate (.rotate (.split 33554397 (.leaf 13 14 18) (.leaf 14 14 17)))) (.rotate (.split 16777216 (.leaf 18 14 10) (.rotate (.split 33553341 (.leaf 13 14 18) (.leaf 14 14 17)))))),(.rotate (.rotate (.split 33553309 (.leaf 12 13 18) (.leaf 13 13 17)))),(.leaf 11 17 12),(.leaf 10 16 11)]⟩,
   ⟨666943,[(.rotate (.split 2112 (.leaf 17 15 15) (.rotate (.split 33554363 (.leaf 14 14 19) (.leaf 15 14 18))))),(.rotate (.split 1122 (.leaf 17 14 14) (.leaf 18 14 13))),(.rotate (.rotate (.split 33554367 (.leaf 12 13 18) (.leaf 13 13 17)))),(.leaf 12 17 11),(.leaf 10 16 10)]⟩,
   ⟨591943,[(.rotate (.split 2112 (.rotate (.split 32469760 (.leaf 15 15 17) (.leaf 16 15 14))) (.split 7576807 (.rotate (.split 33554302 (.leaf 15 14 18) (.leaf 16 14 17))) (.rotate (.rotate (.split 32399872 (.leaf 12 19 16) (.leaf 13 19 15))))))),(.rotate (.split 1122 (.rotate (.split 33518336 (.leaf 14 14 17) (.leaf 15 14 13))) (.rotate (.split 64 (.rotate (.rotate (.split 3382503 (.leaf 15 15 13) (.leaf 18 15 12)))) (.rotate (.split 2097152 (.rotate (.split 1127 (.leaf 17 15 13) (.leaf 18 15 12))) (.leaf 13 18 14))))))),(.rotate (.split 1122 (.leaf 17 13 13) (.leaf 18 13 12))),(.rotate (.rotate (.split 33554427 (.leaf 12 12 17) (.leaf 13 12 16)))),(.leaf 10 16 11)]⟩,
   ⟨976943,[(.rotate (.rotate (.split 33552319 (.leaf 14 15 18) (.leaf 15 15 17)))),(.leaf 14 17 14),(.leaf 13 16 13),(.leaf 12 15 12),(.leaf 10 14 10)]⟩]
theorem check332 : block332.all valid = true := by decide +kernel

def block336 : List Entry :=
  [⟨664443,[(.rotate (.split 2112 (.leaf 17 14 15) (.leaf 19 14 14))),(.leaf 14 18 13),(.leaf 13 18 12),(.leaf 12 17 10),(.leaf 10 16 9)]⟩,
   ⟨589443,[(.rotate (.split 2112 (.leaf 17 15 15) (.rotate (.split 33552319 (.leaf 14 14 19) (.leaf 15 14 18))))),(.rotate (.split 1122 (.leaf 17 14 14) (.leaf 18 14 13))),(.rotate (.rotate (.split 33553309 (.leaf 12 13 18) (.leaf 13 13 17)))),(.leaf 12 17 12),(.leaf 10 16 10)]⟩,
   ⟨276943,[(.rotate (.split 2112 (.leaf 17 14 15) (.rotate (.split 31457181 (.leaf 13 14 20) (.leaf 14 14 18))))),(.rotate (.split 1122 (.leaf 17 13 14) (.leaf 19 13 13))),(.leaf 13 18 12),(.leaf 12 18 10),(.leaf 10 17 9)]⟩,
   ⟨576943,[(.rotate (.rotate (.split 33552319 (.rotate (.rotate (.split 2112 (.leaf 18 14 15) (.rotate (.split 25979736 (.leaf 13 14 20) (.leaf 14 14 19)))))) (.rotate (.rotate (.split 1084647 (.leaf 14 15 15) (.leaf 18 15 14))))))),(.rotate (.rotate (.split 33553309 (.rotate (.rotate (.split 1122 (.leaf 18 13 14) (.rotate (.split 30173050 (.leaf 12 13 20) (.leaf 13 13 19)))))) (.rotate (.rotate (.split 36071 (.leaf 13 14 14) (.leaf 18 14 13))))))),(.rotate (.rotate (.split 33553309 (.rotate (.rotate (.split 1122 (.leaf 18 12 13) (.leaf 19 12 12)))) (.rotate (.rotate (.split 1127 (.leaf 12 13 13) (.leaf 18 13 12))))))),(.rotate (.rotate (.split 33554429 (.leaf 11 12 18) (.leaf 12 12 17)))),(.leaf 10 17 10)]⟩]
theorem check336 : block336.all valid = true := by decide +kernel

def block340 : List Entry :=
  [⟨499443,[(.rotate (.rotate (.split 33551261 (.rotate (.rotate (.split 2112 (.leaf 18 14 15) (.rotate (.split 30310398 (.leaf 13 14 20) (.leaf 14 14 18)))))) (.rotate (.rotate (.split 1084647 (.leaf 14 15 15) (.leaf 18 15 14))))))),(.rotate (.rotate (.split 33553309 (.rotate (.rotate (.split 1122 (.leaf 18 13 14) (.rotate (.split 30308350 (.leaf 12 13 20) (.leaf 13 13 18)))))) (.rotate (.rotate (.split 36071 (.leaf 13 14 14) (.leaf 18 14 13))))))),(.rotate (.rotate (.split 33553309 (.rotate (.rotate (.split 1122 (.leaf 18 12 13) (.leaf 19 12 12)))) (.rotate (.rotate (.split 1127 (.leaf 12 13 13) (.leaf 18 13 12))))))),(.rotate (.rotate (.split 33554429 (.leaf 11 12 18) (.leaf 12 12 17)))),(.leaf 10 17 11)]⟩,
   ⟨588843,[(.rotate (.split 2097250 (.leaf 17 16 14) (.split 3382503 (.leaf 18 16 13) (.leaf 19 16 12)))),(.rotate (.split 1123 (.leaf 17 15 13) (.leaf 18 15 12))),(.leaf 12 18 13),(.leaf 10 17 13),(.leaf 9 16 11)]⟩,
   ⟨648843,[(.rotate (.rotate (.split 31457181 (.leaf 13 14 20) (.leaf 14 14 18)))),(.rotate (.rotate (.split 33553308 (.leaf 12 13 20) (.leaf 13 13 18)))),(.leaf 12 19 12),(.leaf 10 18 10),(.leaf 9 17 9)]⟩,
   ⟨586343,[(.rotate (.split 2097250 (.leaf 17 15 14) (.leaf 19 15 13))),(.leaf 13 18 14),(.leaf 12 18 13),(.leaf 10 17 12),(.leaf 9 16 10)]⟩]
theorem check340 : block340.all valid = true := by decide +kernel

def block344 : List Entry :=
  [⟨273843,[(.rotate (.split 2097250 (.leaf 17 14 14) (.leaf 20 14 13))),(.leaf 13 19 13),(.leaf 12 18 12),(.leaf 10 18 10),(.leaf 9 17 9)]⟩,
   ⟨573843,[(.rotate (.rotate (.split 33552319 (.rotate (.rotate (.split 2097250 (.leaf 18 14 14) (.leaf 20 14 13)))) (.leaf 15 14 18)))),(.rotate (.rotate (.split 33553309 (.rotate (.rotate (.split 1123 (.leaf 18 13 13) (.leaf 20 13 12)))) (.leaf 14 13 18)))),(.rotate (.split 34 (.leaf 17 13 12) (.leaf 19 13 11))),(.leaf 10 18 12),(.leaf 9 17 10)]⟩,
   ⟨198843,[(.rotate (.split 2097250 (.leaf 17 15 14) (.rotate (.split 33552319 (.leaf 14 13 20) (.leaf 15 13 18))))),(.rotate (.split 1123 (.leaf 17 14 13) (.leaf 19 14 12))),(.leaf 12 18 13),(.leaf 10 18 12),(.leaf 9 17 10)]⟩,
   ⟨498843,[(.rotate (.rotate (.split 33554367 (.rotate (.rotate (.split 2097250 (.leaf 18 15 14) (.rotate (.split 25977688 (.leaf 14 13 20) (.leaf 15 13 19)))))) (.rotate (.rotate (.split 2133223 (.leaf 15 16 14) (.leaf 18 16 13))))))),(.rotate (.rotate (.split 33554367 (.rotate (.rotate (.split 1123 (.leaf 18 14 13) (.rotate (.split 25977688 (.leaf 13 12 20) (.leaf 14 12 19)))))) (.rotate (.rotate (.split 1127 (.leaf 12 15 13) (.leaf 18 15 12))))))),(.rotate (.rotate (.split 33553407 (.rotate (.rotate (.split 34 (.leaf 17 13 12) (.leaf 19 13 11)))) (.leaf 14 12 17)))),(.leaf 10 18 12),(.leaf 9 17 11)]⟩]
theorem check344 : block344.all valid = true := by decide +kernel

def block348 : List Entry :=
  [⟨508843,[(.rotate (.split 2097250 (.leaf 17 15 14) (.leaf 19 15 13))),(.leaf 13 18 14),(.leaf 12 18 13),(.leaf 10 17 12),(.leaf 9 16 11)]⟩,
   ⟨496343,[(.rotate (.rotate (.split 33551261 (.rotate (.rotate (.split 2097250 (.leaf 18 14 14) (.leaf 20 14 13)))) (.leaf 15 14 18)))),(.rotate (.rotate (.split 33553309 (.rotate (.rotate (.split 1123 (.leaf 18 13 13) (.leaf 20 13 12)))) (.leaf 14 13 18)))),(.rotate (.split 34 (.leaf 17 13 12) (.leaf 19 13 11))),(.leaf 10 18 12),(.leaf 9 17 11)]⟩,
   ⟨108843,[(.rotate (.rotate (.split 33551261 (.rotate (.rotate (.split 2097250 (.leaf 18 14 14) (.rotate (.split 30310398 (.leaf 13 13 21) (.leaf 14 13 18)))))) (.leaf 15 14 18)))),(.rotate (.rotate (.split 33553309 (.rotate (.rotate (.split 1123 (.leaf 18 13 13) (.rotate (.split 30308350 (.leaf 12 12 21) (.leaf 13 12 18)))))) (.leaf 14 13 18)))),(.rotate (.split 34 (.leaf 17 13 12) (.rotate (.split 33553309 (.leaf 12 11 20) (.leaf 13 11 18))))),(.leaf 10 19 12),(.leaf 9 18 11)]⟩,
   ⟨499468,[(.rotate (.rotate (.split 33554367 (.rotate (.rotate (.split 64 (.rotate (.split 33518552 (.split 30343167 (.split 29224831 (.leaf 12 15 18) (.leaf 13 15 16)) (.leaf 14 15 15)) (.leaf 15 15 13))) (.rotate (.split 33551325 (.rotate (.rotate (.split 2097250 (.rotate (.split 30310398 (.leaf 13 14 18) (.leaf 14 14 14))) (.rotate (.split 30310398 (.rotate (.rotate (.split 3382503 (.leaf 19 13 13) (.leaf 20 13 12)))) (.leaf 14 13 18)))))) (.rotate (.rotate (.split 3146855 (.leaf 14 15 14) (.split 3382503 (.leaf 16 15 13) (.leaf 18 15 12)))))))))) (.rotate (.rotate (.split 36071 (.leaf 13 16 15) (.rotate (.rotate (.split 33554396 (.rotate (.split 1154543 (.leaf 14 16 12) (.leaf 18 16 11))) (.leaf 14 18 11)))))))))),(.rotate (.rotate (.split 33553309 (.rotate (.rotate (.split 1123 (.rotate (.split 30308350 (.leaf 12 13 18) (.leaf 13 13 15))) (.rotate (.split 30308350 (.rotate (.rotate (.split 1154279 (.leaf 19 12 12) (.leaf 20 12 11)))) (.leaf 13 12 18)))))) (.rotate (.rotate (.split 1127 (.leaf 12 14 13) (.split 1154279 (.leaf 14 14 12) (.leaf 18 14 11)))))))),(.rotate (.split 34 (.rotate (.split 33553308 (.leaf 12 12 17) (.leaf 13 12 11))) (.rotate (.split 33553309 (.rotate (.rotate (.split 36071 (.leaf 18 12 11) (.rotate (.split 32405502 (.leaf 11 10 20) (.leaf 12 10 18)))))) (.rotate (.rotate (.split 36071 (.leaf 13 13 11) (.leaf 18 13 10)))))))),(.rotate (.rotate (.split 33554429 (.rotate (.rotate (.split 1127 (.leaf 17 11 10) (.leaf 19 11 9)))) (.leaf 12 10 17)))),(.rotate (.rotate (.split 33554429 (.leaf 10 9 18) (.leaf 11 9 16))))]⟩]
theorem check348 : block348.all valid = true := by decide +kernel

def block352 : List Entry :=
  [⟨732023,[(.rotate (.split 98 (.rotate (.split 29324048 (.leaf 14 15 18) (.leaf 15 15 16))) (.split 3247203 (.leaf 18 15 14) (.leaf 19 15 13)))),(.split 2097152 (.leaf 14 18 13) (.rotate (.split 16777216 (.leaf 18 14 10) (.rotate (.split 33554367 (.leaf 13 14 18) (.leaf 14 14 17)))))),(.leaf 12 18 12),(.leaf 11 17 11),(.leaf 10 16 10)]⟩,
   ⟨654523,[(.rotate (.rotate (.split 33554363 (.rotate (.rotate (.split 98 (.leaf 18 14 15) (.leaf 19 14 14)))) (.rotate (.rotate (.split 1150183 (.leaf 14 15 15) (.leaf 18 15 14))))))),(.split 2097152 (.rotate (.rotate (.split 33554397 (.leaf 13 14 18) (.leaf 14 14 17)))) (.rotate (.split 16777216 (.leaf 18 14 10) (.rotate (.split 33554363 (.leaf 13 14 18) (.leaf 14 14 17)))))),(.leaf 12 18 13),(.leaf 11 17 11),(.leaf 10 16 10)]⟩,
   ⟨1039523,[(.leaf 15 18 14),(.leaf 14 17 13),(.leaf 12 16 12),(.leaf 11 15 10),(.leaf 10 15 9)]⟩,
   ⟨652023,[(.rotate (.rotate (.split 31457181 (.leaf 13 15 19) (.leaf 14 15 18)))),(.leaf 14 18 13),(.leaf 12 18 12),(.leaf 11 17 10),(.leaf 10 16 9)]⟩]
theorem check352 : block352.all valid = true := by decide +kernel

def block356 : List Entry :=
  [⟨277023,[(.rotate (.split 98 (.leaf 17 14 15) (.leaf 19 14 14))),(.leaf 14 18 13),(.leaf 12 18 12),(.leaf 11 17 10),(.leaf 10 16 9)]⟩,
   ⟨639523,[(.rotate (.rotate (.split 31457181 (.rotate (.rotate (.split 98 (.leaf 18 13 15) (.leaf 20 13 14)))) (.leaf 14 15 18)))),(.rotate (.rotate (.split 33553308 (.rotate (.rotate (.split 98 (.leaf 18 12 14) (.leaf 20 12 13)))) (.leaf 13 14 18)))),(.leaf 12 19 12),(.leaf 11 18 10),(.leaf 10 17 9)]⟩,
   ⟨577023,[(.rotate (.rotate (.split 33552319 (.rotate (.rotate (.split 98 (.leaf 18 14 15) (.leaf 19 14 14)))) (.rotate (.rotate (.split 1084519 (.leaf 14 15 15) (.leaf 18 15 14))))))),(.split 2097152 (.rotate (.rotate (.split 33554397 (.leaf 13 14 18) (.leaf 14 14 17)))) (.rotate (.split 16777216 (.leaf 18 14 10) (.rotate (.split 33553343 (.leaf 13 14 18) (.leaf 14 14 17)))))),(.leaf 12 18 13),(.leaf 11 17 12),(.leaf 10 16 10)]⟩,
   ⟨264523,[(.rotate (.rotate (.split 31457181 (.rotate (.rotate (.split 98 (.leaf 18 13 15) (.split 3247203 (.leaf 18 13 14) (.leaf 21 13 13))))) (.leaf 14 15 18)))),(.rotate (.rotate (.split 33553308 (.rotate (.rotate (.split 98 (.leaf 18 12 14) (.leaf 20 12 13)))) (.leaf 13 14 18)))),(.leaf 12 19 12),(.leaf 11 18 10),(.leaf 10 17 9)]⟩]
theorem check356 : block356.all valid = true := by decide +kernel

def block360 : List Entry :=
  [⟨2062023,[(.rotate (.rotate (.split 31456156 (.leaf 13 15 19) (.leaf 14 15 18)))),(.rotate (.rotate (.split 33553308 (.leaf 12 14 19) (.leaf 13 14 18)))),(.leaf 12 18 12),(.leaf 11 17 10),(.leaf 10 16 9)]⟩,
   ⟨499523,[(.rotate (.rotate (.split 33551261 (.rotate (.rotate (.split 98 (.leaf 18 14 15) (.leaf 19 14 14)))) (.rotate (.rotate (.split 1084519 (.leaf 14 15 15) (.leaf 18 15 14))))))),(.split 2097152 (.rotate (.rotate (.split 33554397 (.leaf 13 14 18) (.leaf 14 14 17)))) (.rotate (.split 16777216 (.leaf 18 14 10) (.rotate (.split 33553341 (.leaf 13 14 18) (.leaf 14 14 17)))))),(.leaf 12 18 13),(.leaf 11 17 12),(.leaf 10 16 11)]⟩,
   ⟨591923,[(.rotate (.split 3170 (.rotate (.split 32469760 (.leaf 15 15 17) (.leaf 16 15 14))) (.split 3247203 (.leaf 17 16 14) (.split 7576807 (.leaf 18 16 13) (.leaf 19 16 12))))),(.rotate (.split 1122 (.rotate (.split 33518336 (.leaf 14 14 17) (.leaf 15 14 13))) (.split 3247203 (.leaf 17 15 13) (.leaf 18 15 12)))),(.rotate (.split 1122 (.leaf 17 13 13) (.leaf 18 13 12))),(.rotate (.rotate (.split 33554427 (.leaf 12 12 17) (.leaf 13 12 16)))),(.leaf 11 16 11)]⟩,
   ⟨279423,[(.rotate (.split 3170 (.leaf 17 15 15) (.split 3247203 (.leaf 17 15 14) (.rotate (.split 33554363 (.leaf 14 13 20) (.leaf 15 13 18)))))),(.rotate (.split 1122 (.leaf 17 14 14) (.split 3247203 (.leaf 17 14 13) (.leaf 19 14 12)))),(.rotate (.split 1122 (.leaf 17 13 13) (.leaf 18 13 12))),(.leaf 12 18 11),(.leaf 11 17 10)]⟩]
theorem check360 : block360.all valid = true := by decide +kernel

def block364 : List Entry :=
  [⟨589423,[(.rotate (.split 3170 (.leaf 17 15 15) (.split 3247203 (.leaf 17 15 14) (.leaf 19 15 13)))),(.rotate (.split 1122 (.leaf 17 14 14) (.leaf 18 14 13))),(.rotate (.rotate (.split 33553309 (.leaf 12 13 18) (.leaf 13 13 17)))),(.leaf 12 17 12),(.leaf 11 16 10)]⟩,
   ⟨276923,[(.rotate (.split 3170 (.leaf 17 14 15) (.split 3247203 (.leaf 17 14 14) (.leaf 20 14 13)))),(.rotate (.split 1122 (.leaf 17 13 14) (.leaf 19 13 13))),(.leaf 13 18 12),(.leaf 12 18 10),(.leaf 11 17 9)]⟩,
   ⟨264423,[(.rotate (.rotate (.split 31457181 (.rotate (.rotate (.split 3170 (.leaf 18 13 15) (.split 3247203 (.leaf 18 13 14) (.leaf 21 13 13))))) (.leaf 14 15 18)))),(.rotate (.rotate (.split 33553308 (.rotate (.rotate (.split 1122 (.leaf 18 12 14) (.split 3247203 (.leaf 18 12 13) (.leaf 21 12 12))))) (.leaf 13 14 18)))),(.rotate (.rotate (.split 33554397 (.rotate (.rotate (.split 1122 (.leaf 18 11 13) (.leaf 20 11 12)))) (.leaf 12 13 17)))),(.leaf 12 19 10),(.leaf 11 18 9)]⟩,
   ⟨499423,[(.rotate (.rotate (.split 33551261 (.rotate (.rotate (.split 3170 (.leaf 18 14 15) (.rotate (.split 30310398 (.leaf 13 14 20) (.leaf 14 14 18)))))) (.rotate (.rotate (.split 1084519 (.leaf 14 15 15) (.leaf 18 15 14))))))),(.rotate (.rotate (.split 33553309 (.rotate (.rotate (.split 1122 (.leaf 18 13 14) (.rotate (.split 30308350 (.leaf 12 13 20) (.leaf 13 13 18)))))) (.rotate (.rotate (.split 35943 (.leaf 13 14 14) (.leaf 18 14 13))))))),(.rotate (.rotate (.split 33553309 (.rotate (.rotate (.split 1122 (.leaf 18 12 13) (.leaf 19 12 12)))) (.rotate (.rotate (.split 1123 (.leaf 12 13 13) (.leaf 18 13 12))))))),(.rotate (.rotate (.split 33554429 (.leaf 11 12 18) (.leaf 12 12 17)))),(.leaf 11 17 11)]⟩]
theorem check364 : block364.all valid = true := by decide +kernel

def block368 : List Entry :=
  [⟨651423,[(.rotate (.rotate (.split 33554363 (.leaf 14 14 19) (.leaf 15 14 18)))),(.leaf 13 18 14),(.leaf 12 18 13),(.leaf 10 17 11),(.leaf 9 16 10)]⟩,
   ⟨2151423,[(.leaf 14 18 15),(.leaf 13 18 14),(.leaf 12 17 13),(.leaf 10 16 11),(.leaf 9 15 10)]⟩,
   ⟨588923,[(.rotate (.split 2098275 (.leaf 17 16 14) (.leaf 18 16 13))),(.leaf 13 17 15),(.leaf 12 16 13),(.leaf 10 15 13),(.leaf 9 15 11)]⟩,
   ⟨276423,[(.rotate (.split 2098275 (.leaf 17 15 14) (.leaf 19 15 13))),(.leaf 13 18 14),(.leaf 12 18 13),(.leaf 10 17 11),(.leaf 9 16 10)]⟩]
theorem check368 : block368.all valid = true := by decide +kernel

def block372 : List Entry :=
  [⟨638923,[(.rotate (.rotate (.split 33554363 (.rotate (.rotate (.split 2098275 (.leaf 18 14 14) (.leaf 20 14 13)))) (.leaf 15 14 18)))),(.rotate (.rotate (.split 33554329 (.rotate (.rotate (.split 1123 (.leaf 18 13 13) (.leaf 20 13 12)))) (.leaf 14 13 18)))),(.rotate (.split 35 (.leaf 17 13 12) (.leaf 19 13 11))),(.leaf 10 18 11),(.leaf 9 17 10)]⟩,
   ⟨2138923,[(.rotate (.rotate (.split 33554363 (.leaf 14 14 19) (.leaf 15 14 18)))),(.rotate (.rotate (.split 33554329 (.leaf 13 13 19) (.leaf 14 13 18)))),(.leaf 12 18 13),(.leaf 10 17 11),(.leaf 9 16 10)]⟩,
   ⟨576423,[(.rotate (.split 2098275 (.rotate (.split 32404316 (.leaf 15 14 18) (.leaf 16 14 16))) (.rotate (.rotate (.split 33549209 (.leaf 12 19 16) (.leaf 13 19 15)))))),(.split 2097152 (.rotate (.split 1 (.leaf 16 15 13) (.leaf 18 15 12))) (.leaf 13 18 14)),(.leaf 12 18 13),(.leaf 10 17 13),(.leaf 9 16 11)]⟩,
   ⟨263923,[(.rotate (.rotate (.split 33554363 (.rotate (.rotate (.split 2098275 (.leaf 18 14 14) (.split 3247203 (.leaf 18 14 13) (.leaf 21 14 12))))) (.leaf 15 14 18)))),(.rotate (.rotate (.split 33554329 (.rotate (.rotate (.split 1123 (.leaf 18 13 13) (.leaf 20 13 12)))) (.leaf 14 13 18)))),(.rotate (.split 35 (.leaf 17 13 12) (.leaf 19 13 11))),(.leaf 10 18 11),(.leaf 9 17 10)]⟩]
theorem check372 : block372.all valid = true := by decide +kernel

def block376 : List Entry :=
  [⟨2076423,[(.rotate (.split 2098275 (.leaf 17 16 14) (.leaf 18 16 13))),(.rotate (.rotate (.split 33554427 (.leaf 14 13 18) (.leaf 15 13 17)))),(.leaf 12 17 13),(.leaf 10 16 12),(.leaf 9 15 11)]⟩,
   ⟨201423,[(.rotate (.split 2098275 (.leaf 17 16 14) (.split 3247203 (.leaf 17 16 13) (.leaf 19 16 12)))),(.rotate (.split 1123 (.leaf 17 15 13) (.leaf 18 15 12))),(.leaf 12 18 13),(.leaf 10 17 13),(.leaf 9 16 11)]⟩,
   ⟨1023923,[(.leaf 14 19 14),(.leaf 13 18 13),(.leaf 12 18 12),(.leaf 10 17 10),(.leaf 9 16 9)]⟩,
   ⟨648923,[(.leaf 14 19 14),(.leaf 13 18 13),(.leaf 12 18 12),(.leaf 10 17 10),(.leaf 9 16 9)]⟩]
theorem check376 : block376.all valid = true := by decide +kernel

def block380 : List Entry :=
  [⟨586423,[(.leaf 14 18 15),(.leaf 13 17 14),(.leaf 12 16 13),(.leaf 10 15 12),(.leaf 9 15 10)]⟩,
   ⟨636423,[(.rotate (.rotate (.split 31457181 (.leaf 13 14 20) (.leaf 14 14 18)))),(.rotate (.rotate (.split 33553308 (.leaf 12 13 20) (.leaf 13 13 18)))),(.leaf 12 19 12),(.leaf 10 18 10),(.leaf 9 17 9)]⟩,
   ⟨2448923,[(.leaf 14 18 15),(.leaf 13 17 14),(.leaf 12 17 13),(.leaf 10 16 11),(.leaf 9 14 10)]⟩,
   ⟨573923,[(.rotate (.rotate (.split 33552319 (.leaf 14 14 19) (.leaf 15 14 18)))),(.leaf 13 18 14),(.leaf 12 18 13),(.leaf 10 17 12),(.leaf 9 16 10)]⟩]
theorem check380 : block380.all valid = true := by decide +kernel

def block384 : List Entry :=
  [⟨261423,[(.rotate (.rotate (.split 31457181 (.rotate (.rotate (.split 2098275 (.leaf 18 13 14) (.leaf 21 13 13)))) (.leaf 14 14 18)))),(.rotate (.rotate (.split 33553308 (.leaf 12 13 20) (.leaf 13 13 18)))),(.leaf 12 19 12),(.leaf 10 18 10),(.leaf 9 17 9)]⟩,
   ⟨2073923,[(.leaf 14 18 15),(.leaf 13 18 14),(.leaf 12 17 13),(.leaf 10 16 11),(.leaf 9 15 10)]⟩,
   ⟨198923,[(.rotate (.split 2098275 (.leaf 17 15 14) (.leaf 19 15 13))),(.leaf 13 18 14),(.leaf 12 18 13),(.leaf 10 17 12),(.leaf 9 16 10)]⟩,
   ⟨561423,[(.rotate (.rotate (.split 33552319 (.rotate (.rotate (.split 2098275 (.leaf 18 14 14) (.leaf 20 14 13)))) (.leaf 15 14 18)))),(.rotate (.rotate (.split 33553309 (.rotate (.rotate (.split 1123 (.leaf 18 13 13) (.leaf 20 13 12)))) (.leaf 14 13 18)))),(.rotate (.split 35 (.leaf 17 13 12) (.leaf 19 13 11))),(.leaf 10 18 12),(.leaf 9 17 10)]⟩]
theorem check384 : block384.all valid = true := by decide +kernel

def block388 : List Entry :=
  [⟨248923,[(.rotate (.rotate (.split 31457181 (.rotate (.rotate (.split 2098275 (.leaf 18 13 14) (.leaf 21 13 13)))) (.leaf 14 14 18)))),(.rotate (.rotate (.split 33553308 (.leaf 12 13 20) (.leaf 13 13 18)))),(.leaf 12 19 12),(.leaf 10 19 10),(.leaf 9 17 9)]⟩,
   ⟨2061423,[(.rotate (.rotate (.split 33553309 (.leaf 14 14 19) (.leaf 15 14 18)))),(.rotate (.rotate (.split 33553309 (.leaf 13 13 19) (.leaf 14 13 18)))),(.leaf 12 18 13),(.leaf 10 17 11),(.leaf 9 16 10)]⟩,
   ⟨498923,[(.rotate (.rotate (.split 33554367 (.rotate (.rotate (.split 2098275 (.leaf 18 15 14) (.leaf 19 15 13)))) (.rotate (.rotate (.split 2133095 (.leaf 15 16 14) (.leaf 18 16 13))))))),(.split 2097152 (.rotate (.split 1 (.leaf 16 15 13) (.leaf 18 15 12))) (.leaf 13 18 14)),(.rotate (.rotate (.split 33553407 (.leaf 13 12 18) (.leaf 14 12 17)))),(.leaf 10 17 12),(.leaf 9 16 11)]⟩,
   ⟨186423,[(.rotate (.rotate (.split 33552319 (.rotate (.rotate (.split 2098275 (.leaf 18 14 14) (.split 3247203 (.leaf 18 14 13) (.leaf 21 14 12))))) (.leaf 15 14 18)))),(.rotate (.rotate (.split 33553309 (.rotate (.rotate (.split 1123 (.leaf 18 13 13) (.leaf 20 13 12)))) (.leaf 14 13 18)))),(.rotate (.split 35 (.leaf 17 13 12) (.leaf 19 13 11))),(.leaf 10 18 12),(.leaf 9 17 10)]⟩]
theorem check388 : block388.all valid = true := by decide +kernel

def block392 : List Entry :=
  [⟨2446423,[(.leaf 14 18 14),(.leaf 13 17 13),(.leaf 12 17 12),(.leaf 10 16 10),(.leaf 9 14 9)]⟩,
   ⟨2058923,[(.leaf 14 19 14),(.leaf 13 19 13),(.leaf 12 18 12),(.leaf 10 17 10),(.leaf 9 16 9)]⟩,
   ⟨496423,[(.rotate (.rotate (.split 33551261 (.leaf 14 14 19) (.leaf 15 14 18)))),(.leaf 13 18 14),(.leaf 12 18 13),(.leaf 10 17 12),(.leaf 9 16 11)]⟩,
   ⟨2046423,[(.rotate (.rotate (.split 31456156 (.leaf 13 14 20) (.leaf 14 14 18)))),(.rotate (.rotate (.split 33553308 (.leaf 12 13 20) (.leaf 13 13 18)))),(.leaf 12 19 12),(.leaf 10 18 10),(.leaf 9 16 9)]⟩]
theorem check392 : block392.all valid = true := by decide +kernel

def block396 : List Entry :=
  [⟨483923,[(.rotate (.rotate (.split 33551261 (.rotate (.rotate (.split 2098275 (.leaf 18 14 14) (.leaf 20 14 13)))) (.leaf 15 14 18)))),(.rotate (.rotate (.split 33553309 (.rotate (.rotate (.split 1123 (.leaf 18 13 13) (.leaf 20 13 12)))) (.leaf 14 13 18)))),(.rotate (.split 35 (.leaf 17 13 12) (.leaf 19 13 11))),(.leaf 10 18 12),(.leaf 9 17 11)]⟩,
   ⟨1983923,[(.rotate (.rotate (.split 33554333 (.leaf 14 14 19) (.leaf 15 14 18)))),(.rotate (.rotate (.split 33554333 (.leaf 13 13 19) (.leaf 14 13 18)))),(.leaf 12 18 12),(.leaf 10 17 11),(.leaf 9 16 10)]⟩,
   ⟨108923,[(.rotate (.rotate (.split 33551261 (.rotate (.rotate (.split 2098275 (.leaf 18 14 14) (.rotate (.split 30310398 (.leaf 13 13 21) (.leaf 14 13 18)))))) (.leaf 15 14 18)))),(.rotate (.rotate (.split 33553309 (.rotate (.rotate (.split 1123 (.leaf 18 13 13) (.leaf 20 13 12)))) (.leaf 14 13 18)))),(.rotate (.split 35 (.leaf 17 13 12) (.leaf 19 13 11))),(.leaf 10 18 12),(.leaf 9 17 11)]⟩,
   ⟨109079,[(.rotate (.rotate (.split 33551261 (.leaf 13 14 20) (.leaf 14 14 18)))),(.leaf 12 19 13),(.leaf 11 18 12),(.leaf 10 17 11),(.leaf 9 16 9)]⟩]
theorem check396 : block396.all valid = true := by decide +kernel

end Zakharov.Actual
