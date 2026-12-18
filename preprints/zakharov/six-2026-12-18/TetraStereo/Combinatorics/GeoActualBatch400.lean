import TetraStereo.Combinatorics.GeoActualData

namespace Zakharov.Actual
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

def block400 : List Entry :=
  [⟨109159,[(.leaf 14 19 14),(.leaf 12 18 13),(.leaf 11 17 12),(.leaf 10 16 11),(.leaf 9 15 9)]⟩,
   ⟨499459,[(.rotate (.rotate (.split 33551261 (.split 30310398 (.leaf 12 15 20) (.leaf 13 15 18)) (.leaf 14 15 18)))),(.rotate (.rotate (.split 33553309 (.leaf 12 13 20) (.leaf 13 13 18)))),(.rotate (.rotate (.split 33554397 (.leaf 11 13 19) (.leaf 12 13 17)))),(.leaf 11 18 11),(.leaf 10 17 9)]⟩,
   ⟨496359,[(.rotate (.rotate (.split 33551261 (.leaf 13 14 20) (.leaf 14 14 18)))),(.rotate (.rotate (.split 33553309 (.leaf 12 13 20) (.leaf 13 13 18)))),(.leaf 11 19 12),(.leaf 10 18 11),(.leaf 9 17 9)]⟩,
   ⟨108859,[(.rotate (.rotate (.split 33551261 (.split 30310398 (.leaf 12 14 21) (.leaf 13 14 18)) (.leaf 14 14 18)))),(.rotate (.rotate (.split 33553309 (.rotate (.rotate (.split 64 (.leaf 18 12 13) (.leaf 21 12 12)))) (.leaf 13 13 18)))),(.leaf 11 20 12),(.leaf 10 19 11),(.leaf 9 18 9)]⟩]
theorem check400 : block400.all valid = true := by decide +kernel

def block404 : List Entry :=
  [⟨967039,[(.split 2097152 (.rotate (.rotate (.split 33554363 (.leaf 14 15 18) (.leaf 15 15 17)))) (.rotate (.split 8388608 (.leaf 18 15 13) (.rotate (.split 33552255 (.leaf 14 15 18) (.leaf 15 15 17)))))),(.leaf 14 17 14),(.leaf 12 16 13),(.leaf 11 15 11),(.leaf 10 15 10)]⟩,
   ⟨2154539,[(.leaf 15 18 14),(.leaf 14 18 13),(.leaf 12 17 11),(.leaf 11 16 10),(.leaf 10 15 9)]⟩,
   ⟨499539,[(.rotate (.rotate (.split 33551261 (.leaf 13 15 19) (.leaf 14 15 18)))),(.leaf 14 18 13),(.leaf 12 18 12),(.leaf 11 17 11),(.leaf 10 16 9)]⟩,
   ⟨979439,[(.split 2097152 (.rotate (.rotate (.split 33554363 (.leaf 14 15 18) (.leaf 15 15 17)))) (.rotate (.split 8388608 (.leaf 18 15 13) (.rotate (.split 33552255 (.leaf 14 15 18) (.leaf 15 15 17)))))),(.leaf 14 17 14),(.leaf 13 16 13),(.leaf 11 15 11),(.leaf 10 14 10)]⟩]
theorem check404 : block404.all valid = true := by decide +kernel

def block408 : List Entry :=
  [⟨591939,[(.rotate (.split 2244 (.rotate (.split 33551128 (.leaf 14 15 18) (.leaf 15 15 14))) (.rotate (.split 2048 (.leaf 15 14 18) (.rotate (.split 4194304 (.leaf 14 19 14) (.split 2097152 (.rotate (.split 2278 (.leaf 16 15 14) (.leaf 19 15 13))) (.rotate (.rotate (.split 128 (.rotate (.rotate (.split 7847407 (.leaf 17 15 14) (.leaf 19 15 13)))) (.leaf 14 14 19))))))))))),(.rotate (.split 3140 (.leaf 17 14 14) (.leaf 18 14 13))),(.rotate (.rotate (.split 33554363 (.leaf 12 13 18) (.leaf 13 13 17)))),(.leaf 11 17 11),(.leaf 10 16 10)]⟩,
   ⟨499439,[(.rotate (.rotate (.split 33551261 (.split 30310398 (.leaf 12 15 20) (.leaf 13 15 18)) (.leaf 14 15 18)))),(.rotate (.rotate (.split 33553309 (.rotate (.rotate (.split 3140 (.leaf 18 12 14) (.leaf 20 12 13)))) (.leaf 13 14 18)))),(.rotate (.rotate (.split 33554397 (.leaf 11 13 19) (.leaf 12 13 17)))),(.leaf 11 18 11),(.leaf 10 17 9)]⟩,
   ⟨2153939,[(.leaf 14 18 15),(.leaf 13 18 14),(.leaf 11 17 12),(.leaf 10 16 11),(.leaf 9 15 10)]⟩,
   ⟨2526439,[(.leaf 14 18 14),(.leaf 13 17 13),(.leaf 11 17 11),(.leaf 10 16 10),(.leaf 9 14 9)]⟩]
theorem check408 : block408.all valid = true := by decide +kernel

def block412 : List Entry :=
  [⟨951439,[(.rotate (.rotate (.split 33552187 (.leaf 14 14 19) (.leaf 15 14 18)))),(.leaf 13 18 14),(.leaf 11 18 13),(.leaf 10 17 11),(.leaf 9 16 10)]⟩,
   ⟨2138939,[(.leaf 14 19 14),(.leaf 13 19 13),(.leaf 11 18 11),(.leaf 10 17 10),(.leaf 9 16 9)]⟩,
   ⟨576439,[(.rotate (.split 2100326 (.leaf 18 15 14) (.leaf 19 15 13))),(.leaf 13 18 14),(.leaf 11 18 13),(.leaf 10 17 11),(.leaf 9 16 10)]⟩,
   ⟨2076439,[(.leaf 14 18 15),(.leaf 13 18 14),(.leaf 11 17 12),(.leaf 10 16 11),(.leaf 9 15 10)]⟩]
theorem check412 : block412.all valid = true := by decide +kernel

def block416 : List Entry :=
  [⟨513939,[(.rotate (.split 2100326 (.leaf 17 16 14) (.leaf 18 16 13))),(.leaf 13 17 15),(.leaf 11 16 13),(.leaf 10 15 12),(.leaf 9 15 11)]⟩,
   ⟨201439,[(.rotate (.split 2100326 (.leaf 17 15 14) (.leaf 19 15 13))),(.leaf 13 18 14),(.leaf 11 18 13),(.leaf 10 17 11),(.leaf 9 16 10)]⟩,
   ⟨511439,[(.leaf 14 18 15),(.leaf 13 17 14),(.leaf 11 16 13),(.leaf 10 15 11),(.leaf 9 15 10)]⟩,
   ⟨498939,[(.rotate (.rotate (.split 33552319 (.leaf 14 14 19) (.leaf 15 14 18)))),(.leaf 13 18 14),(.leaf 11 18 13),(.leaf 10 17 11),(.leaf 9 16 10)]⟩]
theorem check416 : block416.all valid = true := by decide +kernel

def block420 : List Entry :=
  [⟨496439,[(.leaf 14 19 14),(.leaf 13 18 13),(.leaf 11 18 12),(.leaf 10 17 11),(.leaf 9 16 9)]⟩,
   ⟨483939,[(.rotate (.rotate (.split 33551261 (.leaf 13 14 20) (.leaf 14 14 18)))),(.rotate (.rotate (.split 33553309 (.leaf 12 13 20) (.leaf 13 13 18)))),(.leaf 11 19 12),(.leaf 10 18 11),(.leaf 9 17 9)]⟩,
   ⟨108939,[(.rotate (.rotate (.split 33551261 (.rotate (.rotate (.split 2100326 (.leaf 18 13 14) (.leaf 21 13 13)))) (.leaf 14 14 18)))),(.rotate (.rotate (.split 33553309 (.leaf 12 13 20) (.leaf 13 13 18)))),(.leaf 11 19 12),(.leaf 10 18 11),(.leaf 9 17 9)]⟩,
   ⟨732019,[(.rotate (.split 64 (.leaf 18 14 15) (.leaf 19 14 14))),(.leaf 14 18 13),(.leaf 12 18 11),(.leaf 11 17 10),(.leaf 10 16 9)]⟩]
theorem check420 : block420.all valid = true := by decide +kernel

def block424 : List Entry :=
  [⟨2154519,[(.leaf 15 18 14),(.leaf 14 18 13),(.leaf 12 17 11),(.leaf 11 16 10),(.leaf 10 15 9)]⟩,
   ⟨499519,[(.rotate (.rotate (.split 33551261 (.leaf 13 15 19) (.leaf 14 15 18)))),(.leaf 14 18 13),(.leaf 12 18 12),(.leaf 11 17 11),(.leaf 10 16 9)]⟩,
   ⟨731519,[(.leaf 14 18 15),(.leaf 12 17 13),(.leaf 11 17 13),(.leaf 10 16 11),(.leaf 9 15 10)]⟩,
   ⟨654019,[(.leaf 14 18 15),(.leaf 12 17 13),(.leaf 11 17 13),(.leaf 10 16 11),(.leaf 9 15 10)]⟩]
theorem check424 : block424.all valid = true := by decide +kernel

def block428 : List Entry :=
  [⟨576519,[(.leaf 14 18 15),(.leaf 12 17 14),(.leaf 11 17 13),(.leaf 10 16 11),(.leaf 9 15 10)]⟩,
   ⟨201519,[(.leaf 14 18 15),(.leaf 12 17 14),(.leaf 11 17 13),(.leaf 10 15 11),(.leaf 9 15 10)]⟩,
   ⟨499019,[(.leaf 14 18 15),(.leaf 12 17 14),(.leaf 11 17 13),(.leaf 10 16 11),(.leaf 9 15 10)]⟩,
   ⟨496519,[(.leaf 14 18 14),(.leaf 12 17 13),(.leaf 11 17 12),(.leaf 10 16 11),(.leaf 9 15 9)]⟩]
theorem check428 : block428.all valid = true := by decide +kernel

def block432 : List Entry :=
  [⟨484019,[(.leaf 14 19 14),(.leaf 12 19 13),(.leaf 11 18 12),(.leaf 10 17 11),(.leaf 9 16 9)]⟩,
   ⟨109019,[(.rotate (.rotate (.split 33551261 (.leaf 13 14 20) (.leaf 14 14 18)))),(.leaf 12 19 13),(.leaf 11 18 12),(.leaf 10 17 11),(.leaf 9 16 9)]⟩,
   ⟨591919,[(.rotate (.split 2112 (.leaf 17 15 15) (.split 7576807 (.leaf 18 15 14) (.leaf 19 15 13)))),(.rotate (.split 3136 (.leaf 17 14 14) (.leaf 18 14 13))),(.rotate (.rotate (.split 33554363 (.leaf 12 13 18) (.leaf 13 13 17)))),(.leaf 11 17 11),(.leaf 10 16 10)]⟩,
   ⟨353799,[(.rotate (.split 3170 (.leaf 17 14 14) (.leaf 20 14 13))),(.leaf 13 19 13),(.leaf 12 18 11),(.leaf 11 18 10),(.leaf 9 17 9)]⟩]
theorem check432 : block432.all valid = true := by decide +kernel

def block436 : List Entry :=
  [⟨278799,[(.rotate (.split 3170 (.leaf 17 15 14) (.split 3247203 (.leaf 17 15 13) (.leaf 20 15 12)))),(.leaf 13 19 13),(.leaf 12 18 13),(.leaf 11 18 11),(.leaf 9 17 10)]⟩,
   ⟨588799,[(.rotate (.split 3170 (.leaf 17 15 14) (.leaf 19 15 13))),(.leaf 13 18 14),(.leaf 12 18 13),(.leaf 11 17 11),(.leaf 9 16 10)]⟩,
   ⟨513799,[(.rotate (.split 3170 (.leaf 17 16 14) (.split 3247203 (.leaf 17 16 13) (.leaf 19 16 12)))),(.rotate (.split 1122 (.leaf 17 15 13) (.leaf 18 15 12))),(.leaf 12 18 13),(.leaf 11 17 12),(.leaf 9 16 11)]⟩,
   ⟨201299,[(.rotate (.split 3170 (.leaf 17 15 14) (.split 3247203 (.leaf 17 15 13) (.leaf 20 15 12)))),(.rotate (.split 1122 (.leaf 17 14 13) (.leaf 19 14 12))),(.leaf 12 18 13),(.leaf 11 18 11),(.leaf 9 17 10)]⟩]
theorem check436 : block436.all valid = true := by decide +kernel

def block440 : List Entry :=
  [⟨511299,[(.rotate (.split 3170 (.leaf 17 15 14) (.leaf 19 15 13))),(.leaf 13 18 14),(.leaf 12 18 13),(.leaf 11 17 11),(.leaf 9 16 10)]⟩,
   ⟨498799,[(.rotate (.rotate (.split 33552319 (.rotate (.rotate (.split 3170 (.leaf 18 14 14) (.leaf 20 14 13)))) (.leaf 15 14 18)))),(.rotate (.rotate (.split 33551295 (.rotate (.rotate (.split 1122 (.leaf 18 13 13) (.leaf 20 13 12)))) (.leaf 14 13 18)))),(.rotate (.split 34 (.leaf 17 13 12) (.leaf 19 13 11))),(.leaf 11 18 11),(.leaf 9 17 10)]⟩,
   ⟨508799,[(.leaf 14 19 14),(.leaf 13 18 13),(.leaf 12 18 12),(.leaf 11 17 11),(.leaf 9 16 9)]⟩,
   ⟨496299,[(.rotate (.rotate (.split 33551261 (.leaf 13 14 20) (.leaf 14 14 18)))),(.rotate (.rotate (.split 33553309 (.leaf 12 13 20) (.leaf 13 13 18)))),(.leaf 12 19 12),(.leaf 11 18 11),(.leaf 9 17 9)]⟩]
theorem check440 : block440.all valid = true := by decide +kernel

def block444 : List Entry :=
  [⟨108799,[(.rotate (.rotate (.split 33551261 (.rotate (.rotate (.split 3170 (.leaf 18 13 14) (.leaf 21 13 13)))) (.leaf 14 14 18)))),(.rotate (.rotate (.split 33553309 (.rotate (.rotate (.split 1122 (.leaf 18 12 13) (.leaf 21 12 12)))) (.leaf 13 13 18)))),(.rotate (.rotate (.split 33554397 (.leaf 11 12 20) (.leaf 12 12 17)))),(.leaf 11 19 11),(.leaf 9 18 9)]⟩,
   ⟨499424,[(.rotate (.rotate (.split 33554367 (.rotate (.rotate (.split 64 (.rotate (.split 33551324 (.rotate (.split 30303351 (.leaf 12 18 13) (.leaf 15 18 12))) (.leaf 14 15 13))) (.rotate (.split 33551325 (.rotate (.rotate (.split 3170 (.leaf 18 13 14) (.rotate (.split 30310398 (.leaf 12 13 20) (.leaf 13 13 18)))))) (.rotate (.rotate (.split 1051747 (.leaf 14 14 14) (.leaf 18 14 13))))))))) (.rotate (.rotate (.split 35943 (.leaf 13 15 15) (.rotate (.rotate (.split 33554396 (.leaf 12 18 15) (.leaf 13 18 11)))))))))),(.rotate (.rotate (.split 33553309 (.rotate (.rotate (.split 1122 (.leaf 18 12 13) (.rotate (.split 32405502 (.leaf 11 12 20) (.leaf 12 12 18)))))) (.rotate (.rotate (.split 1123 (.leaf 12 13 13) (.leaf 18 13 12))))))),(.rotate (.rotate (.split 33554397 (.rotate (.rotate (.split 34 (.leaf 17 11 12) (.rotate (.split 33518526 (.leaf 10 11 20) (.leaf 11 11 18)))))) (.leaf 12 12 17)))),(.rotate (.rotate (.split 33554429 (.rotate (.rotate (.split 2 (.leaf 17 10 11) (.leaf 19 10 10)))) (.leaf 11 11 17)))),(.leaf 9 18 9)]⟩]
theorem check444 : block444.all valid = true := by decide +kernel

end Zakharov.Actual
