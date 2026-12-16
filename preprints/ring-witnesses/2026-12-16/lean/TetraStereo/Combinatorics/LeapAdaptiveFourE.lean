import TetraStereo.Combinatorics.LeapAdaptiveFourD

/-! # Subtrees for the four-error query strategy, part 5 -/
namespace TetraStereo.Combinatorics.Universal.Recover.Adaptive
open Tree

def part4_2400 : Tree :=
  (ask 74 (leaf 7) (ask 5 (leaf 5) (leaf 3)))

def part4_2401 : Tree :=
  (ask 32 (ask 46 (leaf 7) (leaf 5)) (leaf 3))

def part4_2402 : Tree :=
  (ask 86 (ask 93 (ask 44 (ask 14 part4_2399 (leaf 7)) (ask 149 (leaf 7) part4_2400)) (ask 53 (ask 123 (leaf 7) part4_162) (ask 58 part4_137 (leaf 5)))) (ask 53 (ask 81 (ask 116 (leaf 7) part4_2401) (ask 46 part4_430 (leaf 5))) (ask 32 (ask 116 part4_444 part4_604) (leaf 3))))

def part4_2403 : Tree :=
  (ask 123 (ask 193 (ask 86 (ask 58 (leaf 7) part4_52) (ask 116 (leaf 7) part4_286)) (ask 58 (ask 93 (leaf 7) (leaf 5)) (leaf 5))) (ask 58 (ask 93 (ask 128 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5)))

def part4_2404 : Tree :=
  (ask 10 (ask 17 (ask 24 (ask 31 (leaf 7) part4_185) (ask 59 (leaf 7) part4_196)) (ask 27 (leaf 7) (ask 52 (leaf 7) (leaf 5)))) (ask 20 (leaf 7) (ask 55 (leaf 7) (leaf 5))))

def part4_2405 : Tree :=
  (ask 195 (leaf 7) (ask 3 (leaf 5) (leaf 3)))

def part4_2406 : Tree :=
  (ask 81 (ask 88 (leaf 7) (leaf 5)) (leaf 3))

def part4_2407 : Tree :=
  (ask 165 (leaf 7) (leaf 5))

def part4_2408 : Tree :=
  (ask 48 (ask 90 (ask 13 (ask 3 part4_2404 (leaf 7)) (ask 83 (leaf 7) part4_836)) (ask 200 (ask 60 (leaf 7) part4_2405) (ask 20 part4_68 (leaf 5)))) (ask 60 (ask 53 (ask 123 (leaf 7) part4_2406) (ask 88 part4_444 (leaf 5))) (ask 81 (ask 123 part4_2407 part4_387) (leaf 3))))

def part4_2409 : Tree :=
  (ask 60 (ask 165 (ask 20 (ask 13 (leaf 7) part4_390) (ask 200 (leaf 7) part4_286)) (ask 20 (ask 55 (leaf 7) (leaf 5)) (leaf 5))) (ask 20 (ask 125 (ask 90 (leaf 7) part4_220) (leaf 5)) (leaf 5)))

def part4_2410 : Tree :=
  (ask 95 (leaf 7) (ask 165 (leaf 7) (leaf 5)))

def part4_2411 : Tree :=
  (ask 186 (leaf 7) (ask 15 (leaf 5) (leaf 3)))

def part4_2412 : Tree :=
  (ask 81 (ask 165 (leaf 7) (leaf 5)) (ask 9 (leaf 5) (leaf 3)))

def part4_2413 : Tree :=
  (ask 33 (leaf 5) (leaf 3))

def part4_2414 : Tree :=
  (ask 46 (ask 53 (leaf 7) (leaf 5)) (leaf 5))

def part4_2415 : Tree :=
  (ask 83 (ask 60 (ask 116 (ask 81 part4_2410 part4_2411) (ask 46 part4_666 (leaf 5))) (ask 95 (ask 123 part4_2412 (leaf 3)) (ask 3 (leaf 5) part4_2413))) (ask 104 (ask 62 (ask 60 part4_2414 part4_387) (leaf 7)) (leaf 7)))

def part4_2416 : Tree :=
  (ask 12 (leaf 5) (ask 8 (leaf 3) (leaf 2)))

def part4_2417 : Tree :=
  (ask 123 (ask 207 (ask 83 (ask 60 part4_355 part4_2416) (leaf 7)) (ask 60 (ask 81 (leaf 7) (leaf 3)) (leaf 3))) (ask 60 (ask 81 (ask 144 (leaf 7) (leaf 3)) (leaf 3)) (leaf 3)))

def part4_2418 : Tree :=
  (ask 16 (ask 23 (ask 30 (ask 37 (leaf 7) part4_2390) (ask 65 (leaf 7) part4_63)) (ask 13 (leaf 7) (ask 58 (leaf 7) (leaf 5)))) (ask 41 (leaf 7) (ask 76 (leaf 7) (leaf 5))))

def part4_2419 : Tree :=
  (ask 188 (leaf 7) (ask 53 (leaf 7) (ask 5 (leaf 5) (leaf 3))))

def part4_2420 : Tree :=
  (ask 13 (ask 118 (leaf 7) (leaf 5)) (leaf 5))

def part4_2421 : Tree :=
  (ask 62 (leaf 7) (ask 97 (leaf 7) (leaf 5)))

def part4_2422 : Tree :=
  (ask 123 (leaf 7) (ask 12 (leaf 5) (leaf 3)))

def part4_2423 : Tree :=
  (ask 22 (leaf 7) (ask 57 (leaf 7) (leaf 5)))

def part4_2424 : Tree :=
  (ask 95 (leaf 7) (ask 17 (leaf 5) (leaf 3)))

def part4_2425 : Tree :=
  (ask 53 (ask 60 (leaf 7) (leaf 5)) (ask 17 (leaf 5) (leaf 3)))

def part4_2426 : Tree :=
  (ask 74 (leaf 7) (leaf 3))

def part4_2427 : Tree :=
  (ask 20 (ask 27 (ask 83 (ask 9 part4_2418 (leaf 7)) (ask 48 part4_2419 part4_2420)) (ask 137 (ask 48 part4_2421 part4_2422) (ask 62 part4_773 (leaf 5)))) (ask 8 (ask 60 (ask 50 part4_2423 part4_2424) (ask 15 part4_115 (leaf 5))) (ask 137 (ask 36 part4_2425 (leaf 7)) (ask 53 part4_2426 (leaf 3)))))

def part4_2428 : Tree :=
  (ask 53 (ask 67 (leaf 7) (ask 102 (leaf 7) (leaf 5))) (ask 88 (leaf 7) (leaf 5)))

def part4_2429 : Tree :=
  (ask 186 (leaf 7) (ask 3 (leaf 5) (leaf 3)))

def part4_2430 : Tree :=
  (ask 53 (leaf 7) (leaf 3))

def part4_2431 : Tree :=
  (ask 12 (leaf 5) (leaf 3))

def part4_2432 : Tree :=
  (ask 209 (ask 81 (ask 60 (ask 46 part4_2428 part4_430) (ask 102 part4_495 part4_621)) (ask 116 (ask 60 part4_2429 (leaf 3)) (ask 9 (leaf 5) part4_220))) (ask 13 (ask 55 (ask 81 part4_2430 part4_2431) (leaf 7)) (leaf 7)))

def part4_2433 : Tree :=
  (ask 74 (leaf 7) (ask 109 (leaf 7) (leaf 5)))

def part4_2434 : Tree :=
  (ask 121 (ask 53 (ask 60 (ask 67 part4_2433 part4_439) (ask 165 (leaf 7) part4_387)) (ask 158 (leaf 7) (ask 5 (leaf 5) (leaf 3)))) (leaf 7))

def part4_2435 : Tree :=
  (ask 46 (leaf 7) (ask 81 (leaf 7) (ask 116 (leaf 7) (ask 151 (leaf 7) (leaf 5)))))

def part4_2436 : Tree :=
  (ask 26 (ask 33 (ask 47 (leaf 7) (ask 82 (leaf 7) (leaf 5))) (ask 68 (leaf 7) (leaf 5))) (ask 61 (leaf 7) (leaf 5)))

def part4_2437 : Tree :=
  (ask 95 (leaf 7) (ask 8 (leaf 5) (leaf 3)))

def part4_2438 : Tree :=
  (ask 26 (leaf 7) (leaf 3))

def part4_2439 : Tree :=
  (ask 33 (ask 5 (leaf 5) (leaf 3)) (leaf 7))

def part4_2440 : Tree :=
  (ask 137 (leaf 7) (leaf 5))

def part4_2441 : Tree :=
  (ask 114 (ask 12 (ask 74 (ask 5 part4_2436 part4_2437) (ask 5 part4_2438 (leaf 3))) (ask 207 (ask 137 (leaf 7) part4_2439) (ask 67 part4_2440 (leaf 5)))) (ask 51 (ask 93 (ask 200 part4_659 part4_623) (leaf 7)) (leaf 7)))

def part4_2442 : Tree :=
  (ask 53 (ask 74 (ask 137 (leaf 7) (ask 30 part4_1068 (leaf 7))) (ask 95 (ask 116 (leaf 7) (leaf 3)) (leaf 3))) (ask 74 (ask 95 (ask 116 (leaf 7) (leaf 3)) (leaf 3)) (leaf 3)))

def part4_2443 : Tree :=
  (ask 60 (leaf 7) (leaf 3))

def part4_2444 : Tree :=
  (ask 10 (leaf 3) (leaf 2))

def part4_2445 : Tree :=
  (ask 74 (ask 172 (ask 16 (ask 137 part4_2443 part4_604) (leaf 7)) (ask 44 (leaf 5) (ask 23 part4_1528 (leaf 7)))) (ask 16 (ask 22 (leaf 3) (ask 52 (leaf 3) part4_622)) (ask 46 (ask 116 (leaf 7) part4_2444) (leaf 2))))

def part4_2446 : Tree :=
  (ask 44 (leaf 5) (ask 86 (leaf 5) (ask 58 (ask 5 (leaf 5) (leaf 3)) (ask 46 (leaf 7) (leaf 2)))))

def part4_2447 : Tree :=
  (ask 2 (ask 30 (ask 23 (ask 51 part4_2389 part4_2398) (ask 88 part4_2402 part4_2403)) (ask 6 (ask 95 part4_2408 part4_2409) (ask 102 part4_2415 part4_2417))) (ask 32 (ask 79 (ask 6 part4_2427 part4_2432) (ask 16 part4_2434 part4_2435)) (ask 102 (ask 179 part4_2441 part4_2442) (ask 67 part4_2445 part4_2446))))

def part4_2448 : Tree :=
  (ask 21 (ask 28 (ask 35 (ask 42 (leaf 7) part4_100) (ask 70 (leaf 7) part4_471)) (ask 58 (leaf 7) (ask 63 (leaf 7) (leaf 5)))) (ask 51 (leaf 7) (ask 86 (leaf 7) (leaf 5))))

def part4_2449 : Tree :=
  (ask 23 (ask 30 (ask 9 (ask 14 part4_2448 (leaf 7)) (ask 44 (leaf 7) part4_55)) (ask 65 (ask 100 (leaf 7) part4_600) (ask 100 part4_600 (leaf 5)))) (ask 88 (ask 65 (ask 58 (leaf 7) part4_52) (ask 95 (leaf 7) part4_286)) (ask 58 (ask 93 (leaf 7) (leaf 5)) (leaf 5))))

def part4_2450 : Tree :=
  (ask 116 (ask 46 (ask 53 (ask 95 (leaf 7) part4_428) (ask 88 (leaf 7) (leaf 5))) (ask 151 (leaf 7) (ask 10 (leaf 5) (leaf 3)))) (ask 46 (ask 81 (leaf 7) (leaf 5)) (leaf 5)))

def part4_2451 : Tree :=
  (ask 33 (ask 47 (leaf 7) (ask 82 (leaf 7) (leaf 5))) (ask 68 (leaf 7) (leaf 5)))

def part4_2452 : Tree :=
  (ask 12 (ask 74 (ask 5 (ask 26 part4_2451 part4_13) (ask 95 (leaf 7) part4_286)) (ask 5 (ask 26 (leaf 7) (leaf 3)) (leaf 3))) (ask 102 (ask 32 (leaf 7) (ask 137 (leaf 7) part4_604)) (ask 32 (ask 67 (leaf 7) (leaf 5)) (leaf 5))))

def part4_2453 : Tree :=
  (ask 32 (leaf 7) (ask 137 (leaf 7) (ask 16 (ask 5 (leaf 5) (leaf 3)) (leaf 7))))

def part4_2454 : Tree :=
  (ask 81 (ask 32 (ask 53 (ask 1 part4_555 (leaf 7)) (ask 88 (leaf 7) (leaf 5))) (ask 67 (leaf 7) (leaf 5))) (ask 186 (leaf 7) (ask 3 (leaf 5) (leaf 3))))

def part4_2455 : Tree :=
  (ask 1 (ask 15 (ask 50 (leaf 7) (leaf 5)) (leaf 5)) (ask 8 (ask 17 (leaf 5) (leaf 2)) (leaf 7)))

def part4_2456 : Tree :=
  (ask 15 (ask 14 (leaf 5) (ask 2 (leaf 5) (leaf 3))) (leaf 5))

def part4_2457 : Tree :=
  (ask 144 (ask 3 (ask 17 (ask 31 part4_12 part4_330) (ask 52 (leaf 7) (leaf 5))) (ask 123 (leaf 7) (ask 6 (leaf 5) (leaf 3)))) (ask 3 (ask 24 (leaf 7) (leaf 3)) (leaf 3)))

def part4_2458 : Tree :=
  (ask 3 (ask 165 (ask 1 (ask 15 (leaf 7) (leaf 5)) (leaf 7)) (leaf 5)) (ask 165 (leaf 7) (ask 31 (ask 12 (leaf 5) (leaf 3)) (leaf 7))))

def part4_2459 : Tree :=
  (ask 2 (ask 30 (ask 65 (leaf 7) (leaf 5)) (leaf 5)) (ask 23 (ask 6 (leaf 5) (leaf 2)) (leaf 7)))

def part4_2460 : Tree :=
  (ask 5 (ask 9 (leaf 5) (ask 3 (leaf 5) (leaf 3))) (leaf 5))

def part4_2461 : Tree :=
  (ask 40 (ask 9 (leaf 5) (ask 3 (leaf 5) (leaf 3))) (leaf 5))

def part4_2462 : Tree :=
  (ask 60 (ask 165 (ask 2 (ask 16 part4_2449 part4_2450) (ask 79 part4_2452 part4_2453)) (ask 200 (ask 95 part4_2454 part4_2455) (ask 95 part4_566 part4_2456))) (ask 95 (ask 200 (ask 10 part4_2457 part4_2458) (ask 165 part4_2459 part4_2460)) (ask 165 (ask 200 part4_566 part4_2456) (ask 10 part4_2461 (leaf 5)))))

def part4_2463 : Tree :=
  (ask 2 (ask 16 (ask 23 (ask 30 (leaf 7) part4_49) (ask 58 (leaf 7) part4_52)) (ask 61 (leaf 7) (ask 51 (leaf 7) (leaf 5)))) (ask 47 (leaf 7) (ask 82 (leaf 7) (leaf 5))))

def part4_2464 : Tree :=
  (ask 151 (leaf 7) (ask 186 (leaf 7) (leaf 5)))

def part4_2465 : Tree :=
  (ask 26 (ask 12 (ask 33 (ask 9 part4_2463 (leaf 7)) (ask 68 part4_226 part4_42)) (ask 32 (ask 33 part4_386 part4_84) (ask 47 part4_32 (leaf 5)))) (ask 46 (ask 32 (ask 53 part4_2464 part4_452) (ask 137 (leaf 7) part4_286)) (ask 151 (ask 186 (leaf 7) (leaf 5)) (leaf 5))))

def part4_2466 : Tree :=
  (ask 1 (ask 22 (ask 50 (leaf 7) (ask 85 (leaf 7) (leaf 5))) (ask 57 (leaf 7) (leaf 5))) (ask 36 (leaf 7) (leaf 5)))

def part4_2467 : Tree :=
  (ask 53 (leaf 7) (ask 2 (leaf 5) (leaf 3)))

def part4_2468 : Tree :=
  (ask 200 (leaf 7) (ask 2 (leaf 5) (leaf 3)))

def part4_2469 : Tree :=
  (ask 25 (leaf 7) (leaf 5))

def part4_2470 : Tree :=
  (ask 19 (ask 15 (ask 179 (ask 8 part4_2466 part4_2467) (ask 8 part4_1584 (leaf 3))) (ask 165 (ask 95 (leaf 7) part4_2468) (ask 25 part4_495 (leaf 5)))) (ask 95 (leaf 7) (ask 82 (ask 53 part4_2469 part4_479) (leaf 7))))

def part4_2471 : Tree :=
  (ask 165 (leaf 7) (ask 200 (leaf 7) (leaf 5)))

def part4_2472 : Tree :=
  (ask 95 (ask 102 (ask 46 (ask 53 part4_2471 part4_452) (ask 151 (leaf 7) (leaf 5))) (ask 207 (leaf 7) (ask 3 (leaf 5) (leaf 3)))) (ask 165 (ask 200 (leaf 7) (ask 2 (leaf 5) (leaf 3))) (leaf 5)))

def part4_2473 : Tree :=
  (ask 95 (ask 165 (ask 200 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5))

def part4_2474 : Tree :=
  (ask 53 (ask 151 (leaf 7) (ask 2 (ask 16 (leaf 7) (leaf 5)) (leaf 7))) (ask 88 (leaf 7) (leaf 5)))

def part4_2475 : Tree :=
  (ask 95 (ask 46 (ask 32 (ask 25 part4_2474 part4_596) (ask 137 (leaf 7) part4_604)) (ask 151 (ask 2 part4_873 (leaf 7)) (leaf 5))) (ask 25 (ask 32 (ask 200 part4_355 part4_286) (leaf 3)) (ask 14 (leaf 5) (ask 2 (leaf 5) (leaf 3)))))

def part4_2476 : Tree :=
  (ask 32 (ask 53 (ask 95 (ask 46 (leaf 7) (leaf 5)) (ask 2 (leaf 5) (leaf 3))) (leaf 3)) (leaf 3))

def part4_2477 : Tree :=
  (ask 151 (ask 32 (ask 95 (ask 3 part4_896 (leaf 7)) (ask 8 (leaf 5) (leaf 3))) (leaf 3)) (ask 14 (leaf 5) (ask 2 (leaf 5) (leaf 3))))

def part4_2478 : Tree :=
  (ask 14 (leaf 5) (ask 29 (leaf 5) (ask 2 (leaf 5) (leaf 3))))

def part4_2479 : Tree :=
  (ask 109 (leaf 7) (ask 144 (leaf 7) (leaf 5)))

def part4_2480 : Tree :=
  (ask 186 (ask 32 (ask 25 (ask 46 part4_2479 part4_430) (ask 60 (leaf 7) (leaf 5))) (ask 137 (leaf 7) (ask 5 (leaf 5) (leaf 3)))) (ask 46 (ask 116 (leaf 7) (leaf 5)) (leaf 5)))

def part4_2481 : Tree :=
  (ask 60 (ask 32 (ask 116 (ask 25 (leaf 7) (leaf 5)) (ask 14 (leaf 5) (leaf 3))) (leaf 3)) (ask 8 (leaf 5) (ask 2 (leaf 5) (leaf 3))))

def part4_2482 : Tree :=
  (ask 179 (ask 116 (ask 25 (leaf 7) (leaf 5)) (ask 8 (leaf 5) (ask 6 (leaf 3) (leaf 2)))) (leaf 3))

def part4_2483 : Tree :=
  (ask 137 (ask 95 (ask 46 (ask 88 (leaf 7) (leaf 5)) (leaf 5)) (ask 14 (leaf 5) (leaf 3))) (leaf 3))

def part4_2484 : Tree :=
  (ask 74 (ask 116 (ask 60 (ask 5 part4_2465 part4_2470) (ask 25 part4_2472 part4_2473)) (ask 186 (ask 179 part4_2475 part4_2476) (ask 46 part4_2477 part4_2478))) (ask 53 (ask 158 (ask 95 part4_2480 part4_2481) (ask 137 part4_2482 (leaf 3))) (ask 32 (ask 179 part4_2483 (leaf 3)) (leaf 3))))

def part4_2485 : Tree :=
  (ask 53 (leaf 7) (ask 88 (leaf 7) (leaf 5)))

def part4_2486 : Tree :=
  (ask 25 (ask 32 (ask 60 (ask 46 part4_2485 part4_925) (ask 165 (leaf 7) part4_220)) (ask 137 (leaf 7) (ask 5 (leaf 5) (leaf 3)))) (ask 60 (ask 95 (leaf 7) (ask 1 (leaf 5) (leaf 2))) (leaf 5)))

def part4_2487 : Tree :=
  (ask 46 (ask 32 (ask 95 (ask 3 part4_896 (leaf 7)) (ask 8 (leaf 5) (leaf 3))) (leaf 3)) (ask 14 (leaf 5) (ask 2 (leaf 5) (leaf 3))))

def part4_2488 : Tree :=
  (ask 53 (ask 95 (ask 46 (leaf 7) (leaf 5)) (ask 14 (leaf 5) (leaf 3))) (leaf 3))

def part4_2489 : Tree :=
  (ask 16 (ask 72 (ask 15 (ask 86 (leaf 7) part4_604) (ask 3 (leaf 5) (leaf 3))) (leaf 3)) (ask 9 (leaf 5) (ask 15 (ask 46 (leaf 7) (leaf 5)) (ask 3 (leaf 5) (leaf 3)))))

def part4_2490 : Tree :=
  (ask 16 (leaf 3) (ask 2 (ask 3 (leaf 5) (leaf 3)) (leaf 3)))

def part4_2491 : Tree :=
  (ask 29 (ask 9 (leaf 5) (ask 3 (leaf 5) (leaf 3))) (ask 32 (ask 116 (leaf 7) (ask 8 (leaf 5) (leaf 3))) (leaf 3)))

def part4_2492 : Tree :=
  (ask 16 (ask 9 (leaf 5) (ask 3 (leaf 5) (leaf 3))) (leaf 5))

def part4_2493 : Tree :=
  (ask 123 (ask 95 (ask 2 (ask 16 (leaf 7) (leaf 5)) (leaf 7)) (ask 17 (leaf 5) (ask 3 (leaf 3) (leaf 2)))) (leaf 2))

def part4_2494 : Tree :=
  (ask 1 (ask 2 (ask 8 (leaf 5) (leaf 3)) (leaf 3)) (ask 29 (leaf 5) (ask 17 (leaf 5) (ask 3 (leaf 3) (leaf 2)))))

def part4_2495 : Tree :=
  (ask 1 (ask 31 (leaf 3) (ask 2 (leaf 5) (leaf 3))) (ask 9 (leaf 5) (ask 3 (leaf 5) (ask 13 (leaf 3) (leaf 2)))))

def part4_2496 : Tree :=
  (ask 1 (ask 9 (leaf 5) (ask 3 (leaf 5) (leaf 3))) (leaf 5))

def part4_2497 : Tree :=
  (ask 29 (leaf 5) (ask 17 (leaf 5) (ask 1 (leaf 3) (leaf 2))))

def part4_2498 : Tree :=
  (ask 151 (ask 186 (ask 74 (ask 116 part4_2486 part4_2487) (ask 32 part4_2488 (leaf 3))) (ask 1 (ask 29 part4_2489 part4_2490) (ask 46 part4_2491 part4_2492))) (ask 46 (ask 186 (ask 116 part4_2493 part4_2494) (ask 16 part4_2495 part4_2496)) (ask 16 (ask 76 part4_2497 (leaf 5)) (leaf 5))))

def part4_2499 : Tree :=
  (ask 80 (leaf 7) (ask 115 (leaf 7) (leaf 5)))

def part4_2500 : Tree :=
  (ask 2 (ask 16 (ask 23 (ask 10 (leaf 7) part4_2499) (ask 58 (leaf 7) part4_52)) (ask 66 (leaf 7) (ask 51 (leaf 7) (leaf 5)))) (ask 52 (leaf 7) (ask 87 (leaf 7) (leaf 5))))

def part4_2501 : Tree :=
  (ask 101 (leaf 7) (ask 136 (leaf 7) (leaf 5)))

def part4_2502 : Tree :=
  (ask 101 (ask 136 (leaf 7) (leaf 5)) (leaf 5))

def part4_2503 : Tree :=
  (ask 10 (leaf 7) (ask 80 (leaf 7) (leaf 5)))

def part4_2504 : Tree :=
  (ask 81 (leaf 7) (ask 15 (leaf 5) (leaf 3)))

def part4_2505 : Tree :=
  (ask 17 (ask 45 (ask 31 (ask 9 part4_2500 (leaf 7)) (ask 66 part4_2501 part4_2502)) (ask 95 (ask 66 part4_2503 part4_2504) (ask 10 part4_1083 (leaf 5)))) (ask 102 (ask 11 (ask 25 part4_353 part4_495) (ask 32 part4_355 (leaf 3))) (ask 32 (ask 67 (leaf 7) (leaf 5)) (leaf 5))))

def part4_2506 : Tree :=
  (ask 1 (ask 22 (ask 43 (leaf 7) (ask 78 (leaf 7) (leaf 5))) (ask 57 (leaf 7) (leaf 5))) (ask 36 (leaf 7) (leaf 5)))

def part4_2507 : Tree :=
  (ask 120 (leaf 7) (ask 6 (leaf 5) (leaf 3)))

def part4_2508 : Tree :=
  (ask 102 (leaf 7) (leaf 3))

def part4_2509 : Tree :=
  (ask 50 (ask 6 (leaf 5) (leaf 3)) (leaf 7))

def part4_2510 : Tree :=
  (ask 59 (ask 8 (ask 99 (ask 15 part4_2506 part4_2507) (ask 81 part4_2508 (leaf 3))) (ask 158 (ask 123 (leaf 7) part4_2509) (ask 123 part4_441 (leaf 5)))) (ask 123 (leaf 7) (ask 17 (ask 80 part4_211 (leaf 7)) (leaf 7))))

def part4_2511 : Tree :=
  (ask 123 (leaf 7) (ask 1 (ask 8 (leaf 7) (leaf 5)) (leaf 7)))

def part4_2512 : Tree :=
  (ask 193 (ask 81 (ask 25 (ask 32 part4_2511 part4_659) (ask 95 (leaf 7) (leaf 5))) (ask 186 (leaf 7) (ask 3 (leaf 5) (leaf 3)))) (ask 123 (ask 1 (ask 8 (leaf 7) (leaf 5)) (leaf 7)) (leaf 5)))

def part4_2513 : Tree :=
  (ask 123 (ask 193 (ask 1 (ask 8 (leaf 7) (leaf 5)) (leaf 7)) (leaf 5)) (leaf 5))

def part4_2514 : Tree :=
  (ask 193 (ask 32 (ask 81 (ask 25 part4_1542 part4_495) (ask 186 (leaf 7) part4_220)) (ask 158 (ask 67 (leaf 7) (leaf 5)) (ask 6 (leaf 3) (leaf 2)))) (ask 88 (ask 123 (leaf 7) (leaf 5)) (leaf 5)))

def part4_2515 : Tree :=
  (ask 81 (ask 32 (ask 158 (ask 46 (leaf 7) (leaf 5)) (ask 5 (leaf 5) (leaf 3))) (leaf 3)) (ask 14 (leaf 5) (ask 2 (leaf 5) (leaf 3))))

def part4_2516 : Tree :=
  (ask 46 (ask 11 (ask 88 (leaf 7) (leaf 5)) (ask 2 (leaf 5) (leaf 3))) (leaf 5))

def part4_2517 : Tree :=
  (ask 123 (ask 25 (ask 11 (ask 88 part4_2410 part4_577) (ask 46 (leaf 7) (leaf 5))) (ask 95 (ask 165 (leaf 7) (leaf 5)) (leaf 5))) (ask 158 (ask 165 (ask 88 (leaf 7) (leaf 5)) (ask 6 (leaf 5) (leaf 3))) (leaf 5)))

def part4_2518 : Tree :=
  (ask 11 (ask 207 (ask 123 (ask 25 part4_355 (leaf 5)) (ask 9 (leaf 5) (leaf 3))) (leaf 3)) (ask 12 (leaf 5) (ask 27 (leaf 5) (leaf 3))))

def part4_2519 : Tree :=
  (ask 186 (ask 123 (ask 25 (ask 32 (leaf 7) (leaf 5)) (leaf 5)) (ask 6 (leaf 5) (leaf 3))) (ask 2 (leaf 3) (ask 8 (leaf 3) (leaf 2))))

def part4_2520 : Tree :=
  (ask 9 (ask 24 (ask 54 (leaf 5) (leaf 3)) (leaf 3)) (leaf 3))

def part4_2521 : Tree :=
  (ask 32 (ask 186 (ask 88 (ask 95 (leaf 7) (leaf 5)) (leaf 5)) (ask 12 (leaf 5) (ask 2 (leaf 3) (leaf 2)))) (ask 10 (ask 16 (leaf 3) (leaf 2)) (leaf 2)))

def part4_2522 : Tree :=
  (ask 10 (ask 12 (ask 27 (leaf 5) (leaf 3)) (leaf 3)) (ask 24 (leaf 5) (ask 12 (leaf 5) (ask 16 (leaf 3) (leaf 2)))))

def part4_2523 : Tree :=
  (ask 54 (leaf 5) (ask 12 (leaf 5) (ask 10 (leaf 3) (leaf 2))))

def part4_2524 : Tree :=
  (ask 60 (ask 116 (ask 88 (ask 3 part4_2505 part4_2510) (ask 158 part4_2512 part4_2513)) (ask 151 (ask 11 part4_2514 part4_2515) (ask 81 part4_2516 (leaf 5)))) (ask 200 (ask 102 (ask 81 part4_2517 part4_2518) (ask 81 part4_2519 part4_2520)) (ask 25 (ask 165 part4_2521 part4_2522) (ask 24 (leaf 5) part4_2523))))

def part4_2525 : Tree :=
  (ask 25 (leaf 7) (ask 60 (leaf 7) (leaf 5)))

def part4_2526 : Tree :=
  (ask 48 (ask 20 (ask 13 (ask 34 part4_2525 part4_1504) (ask 83 (leaf 7) (leaf 5))) (ask 55 (ask 90 (leaf 7) (leaf 5)) (leaf 5))) (ask 193 (ask 60 (ask 88 (leaf 7) (leaf 5)) (ask 24 (leaf 5) part4_1551)) (leaf 5)))

def part4_2527 : Tree :=
  (ask 104 (ask 102 (ask 60 (ask 11 part4_452 (leaf 5)) (ask 9 (leaf 5) (leaf 3))) (ask 2 (leaf 3) (ask 8 (leaf 3) (leaf 2)))) (ask 74 (ask 60 (leaf 7) (ask 102 (leaf 7) part4_1551)) (ask 46 (ask 60 (leaf 7) (leaf 2)) (leaf 2))))

def part4_2528 : Tree :=
  (ask 172 (ask 60 (ask 158 (leaf 7) (ask 5 (leaf 5) (leaf 3))) (ask 24 (leaf 5) (ask 10 (leaf 3) (leaf 2)))) (leaf 2))

def part4_2529 : Tree :=
  (ask 60 (ask 123 (ask 11 (leaf 7) (leaf 5)) (ask 9 (leaf 5) (leaf 3))) (ask 9 (ask 24 (leaf 5) (leaf 3)) (leaf 3)))

def part4_2530 : Tree :=
  (ask 12 (leaf 5) (ask 24 (leaf 5) (ask 10 (leaf 3) (leaf 2))))

def part4_2531 : Tree :=
  (ask 10 (leaf 3) (ask 22 (leaf 3) (ask 2 (leaf 3) (leaf 2))))

def part4_2532 : Tree :=
  (ask 10 (ask 46 (leaf 3) (ask 12 (leaf 5) (ask 2 (leaf 3) (leaf 2)))) (ask 2 (ask 24 (leaf 5) (ask 22 (leaf 3) (leaf 2))) (leaf 2)))

def part4_2533 : Tree :=
  (ask 74 (ask 60 (ask 32 (leaf 7) (leaf 5)) (ask 2 (leaf 3) (leaf 2))) (leaf 2))

def part4_2534 : Tree :=
  (ask 10 (leaf 3) (ask 6 (leaf 5) (ask 2 (leaf 3) (leaf 2))))

def part4_2535 : Tree :=
  (ask 58 (leaf 3) (ask 6 (leaf 5) (ask 2 (leaf 3) (leaf 2))))

def part4_2536 : Tree :=
  (ask 46 (leaf 3) (ask 24 (leaf 5) (ask 2 (leaf 3) (leaf 2))))

def part4_2537 : Tree :=
  (ask 207 (ask 81 (ask 32 (ask 6 part4_2526 part4_2527) (ask 46 part4_2528 (leaf 2))) (ask 102 (ask 116 part4_2529 part4_2530) (ask 16 part4_2531 part4_2532))) (ask 81 (ask 123 (ask 165 part4_2533 part4_2534) (ask 28 (leaf 3) part4_2535)) (ask 9 (ask 16 (leaf 3) part4_2536) (leaf 3))))

def part4_2538 : Tree :=
  (ask 21 (ask 63 (ask 35 (ask 56 part4_1542 part4_548) (ask 140 (leaf 7) part4_286)) (ask 98 (ask 133 (leaf 7) (leaf 5)) (leaf 5))) (ask 11 (ask 81 (ask 88 (leaf 7) (leaf 5)) (ask 15 (leaf 5) (leaf 3))) (leaf 5)))

def part4_2539 : Tree :=
  (ask 9 (ask 35 (ask 30 (ask 16 part4_462 (leaf 5)) (ask 12 (leaf 5) (leaf 3))) (leaf 5)) (ask 84 (ask 105 (leaf 7) (ask 24 (leaf 5) (leaf 3))) (leaf 3)))

def part4_2540 : Tree :=
  (ask 84 (ask 81 (ask 25 (ask 63 (leaf 7) (leaf 5)) (leaf 5)) (ask 27 (leaf 5) (ask 5 (leaf 3) (leaf 2)))) (leaf 3))

def part4_2541 : Tree :=
  (ask 12 (ask 103 (ask 5 (ask 21 part4_444 part4_508) (ask 2 (leaf 5) (leaf 3))) (leaf 5)) (ask 42 (ask 98 (ask 60 (leaf 7) (leaf 3)) (ask 2 (leaf 5) (leaf 3))) (leaf 3)))

def part4_2542 : Tree :=
  (ask 9 (leaf 5) (ask 12 (leaf 5) (ask 27 (leaf 5) (leaf 3))))

def part4_2543 : Tree :=
  (ask 43 (leaf 3) (ask 29 (ask 2 (leaf 5) (leaf 3)) (leaf 3)))

def part4_2544 : Tree :=
  (ask 2 (ask 12 (leaf 5) (ask 9 (leaf 5) (leaf 3))) (ask 17 (ask 29 (leaf 5) (leaf 3)) (leaf 3)))

def part4_2545 : Tree :=
  (ask 84 (ask 21 (ask 35 (ask 42 part4_462 (leaf 5)) (leaf 5)) (ask 9 (leaf 5) (leaf 3))) (leaf 3))

def part4_2546 : Tree :=
  (ask 13 (ask 43 (leaf 3) (ask 9 (leaf 5) (leaf 3))) (ask 9 (leaf 5) (ask 24 (leaf 5) (leaf 3))))

def part4_2547 : Tree :=
  (ask 88 (leaf 3) (ask 44 (leaf 5) (ask 10 (leaf 3) (leaf 2))))

def part4_2548 : Tree :=
  (ask 29 (ask 9 (leaf 5) (leaf 3)) (leaf 3))

def part4_2549 : Tree :=
  (ask 32 (ask 158 (ask 207 (ask 60 part4_2538 part4_2539) (ask 42 part4_2540 (leaf 3))) (ask 14 (ask 88 part4_2541 part4_2542) (ask 13 part4_2543 part4_2544))) (ask 119 (ask 14 (ask 98 part4_2545 part4_2546) (ask 58 (leaf 3) part4_2547)) (ask 13 (leaf 3) (ask 14 part4_2548 (leaf 3)))))

def part4_2550 : Tree :=
  (ask 102 (ask 60 (ask 11 (ask 123 (leaf 7) (leaf 5)) (leaf 5)) (ask 12 (leaf 5) (leaf 3))) (leaf 3))

def part4_2551 : Tree :=
  (ask 58 (ask 13 (leaf 3) (ask 2 (leaf 5) (leaf 3))) (ask 14 (leaf 5) (ask 2 (leaf 5) (ask 10 (leaf 3) (leaf 2)))))

def part4_2552 : Tree :=
  (ask 14 (leaf 5) (ask 34 (leaf 5) (ask 2 (leaf 5) (leaf 2))))

def part4_2553 : Tree :=
  (ask 34 (ask 54 (leaf 5) (ask 12 (leaf 5) (ask 10 (leaf 3) (leaf 2)))) (ask 2 (ask 14 (leaf 5) (leaf 2)) (leaf 2)))

def part4_2554 : Tree :=
  (ask 77 (leaf 5) (ask 123 (ask 11 (leaf 7) (leaf 3)) (ask 14 (leaf 5) (leaf 3))))

def part4_2555 : Tree :=
  (ask 74 (ask 123 (leaf 7) (ask 158 (ask 60 (leaf 7) (leaf 3)) (ask 12 (leaf 5) (leaf 3)))) (ask 11 (ask 60 (leaf 7) (leaf 3)) (leaf 3)))

def part4_2556 : Tree :=
  (ask 179 (ask 123 (leaf 7) (ask 9 (leaf 5) (leaf 3))) (leaf 3))

def part4_2557 : Tree :=
  (ask 2 (leaf 5) (ask 14 (leaf 5) (ask 10 (leaf 3) (leaf 2))))

def part4_2558 : Tree :=
  (ask 42 (leaf 5) (leaf 7))

def part4_2559 : Tree :=
  (ask 133 (leaf 3) (ask 49 (ask 14 (leaf 5) (leaf 3)) (ask 21 (leaf 5) (ask 35 (leaf 5) part4_2558))))

def part4_2560 : Tree :=
  (ask 119 (ask 193 (ask 88 (ask 158 part4_2550 part4_2551) (ask 24 part4_2552 part4_2553)) (ask 13 (ask 24 (leaf 5) part4_2523) (leaf 5))) (ask 88 (ask 32 (ask 42 part4_2554 part4_2555) (ask 74 part4_2556 (leaf 3))) (ask 77 (ask 13 part4_2557 (leaf 5)) (ask 84 part4_2077 part4_2559))))

def part4_2561 : Tree :=
  (ask 12 (ask 19 (ask 26 (ask 33 (leaf 7) part4_37) (ask 61 (leaf 7) part4_10)) (ask 24 (leaf 7) (ask 54 (leaf 7) (leaf 5)))) (ask 17 (leaf 7) (ask 52 (leaf 7) (leaf 5))))

def part4_2562 : Tree :=
  (ask 116 (leaf 7) (ask 2 (leaf 5) (leaf 3)))

def part4_2563 : Tree :=
  (ask 45 (ask 101 (ask 10 (ask 5 part4_2561 (leaf 7)) (ask 80 (leaf 7) part4_323)) (ask 66 (ask 206 (leaf 7) part4_2562) (ask 31 part4_1085 (leaf 5)))) (ask 95 (ask 66 (ask 10 (leaf 7) part4_1083) (ask 81 (leaf 7) part4_508)) (ask 10 (ask 80 (leaf 7) (leaf 5)) (leaf 5))))

def part4_2564 : Tree :=
  (ask 5 (ask 144 (ask 26 (ask 19 (leaf 7) part4_194) (ask 116 (leaf 7) part4_1488)) (ask 19 (ask 54 (leaf 7) (leaf 5)) (leaf 5))) (ask 116 (ask 12 (ask 74 part4_2469 part4_286) (leaf 7)) (ask 32 (ask 53 (leaf 7) (leaf 3)) (leaf 3))))

def part4_2565 : Tree :=
  (ask 74 (ask 88 (leaf 7) (ask 123 (leaf 7) (leaf 5))) (ask 144 (leaf 7) (leaf 5)))

def part4_2566 : Tree :=
  (ask 53 (ask 207 (ask 81 (ask 25 part4_2565 part4_495) (ask 186 (leaf 7) part4_387)) (ask 81 (ask 123 (leaf 7) (leaf 3)) (leaf 3))) (ask 88 (ask 123 (ask 32 (leaf 7) (leaf 3)) (ask 13 (leaf 3) part4_559)) (leaf 5)))

def part4_2567 : Tree :=
  (ask 123 (leaf 7) (ask 17 (ask 59 (ask 6 (leaf 5) (leaf 3)) (leaf 7)) (leaf 7)))

def part4_2568 : Tree :=
  (ask 81 (ask 25 (ask 53 (ask 144 (leaf 7) part4_1041) (ask 88 (leaf 7) (leaf 5))) (ask 95 (leaf 7) (leaf 5))) (ask 123 (ask 46 (leaf 7) (leaf 5)) (ask 1 (leaf 3) (leaf 2))))

def part4_2569 : Tree :=
  (ask 144 (ask 25 (ask 53 (ask 1 part4_176 (leaf 7)) (leaf 2)) (leaf 2)) (ask 17 (leaf 5) (ask 1 (leaf 5) (leaf 2))))

def part4_2570 : Tree :=
  (ask 179 (ask 1 (ask 29 (leaf 7) (leaf 5)) (leaf 7)) (ask 17 (leaf 5) (ask 5 (leaf 5) (ask 1 (leaf 3) (leaf 2)))))

def part4_2571 : Tree :=
  (ask 200 (ask 81 (ask 25 (ask 53 part4_2433 part4_452) (ask 165 (leaf 7) (leaf 5))) (ask 186 (leaf 7) (ask 3 (leaf 5) (leaf 3)))) (ask 25 (ask 165 (leaf 7) (leaf 5)) (leaf 5)))

def part4_2572 : Tree :=
  (ask 74 (ask 81 (ask 165 (ask 109 (leaf 7) (leaf 5)) (ask 3 (leaf 5) (leaf 3))) (leaf 3)) (ask 12 (leaf 5) (ask 3 (leaf 5) (leaf 3))))

def part4_2573 : Tree :=
  (ask 123 (ask 144 (ask 25 (leaf 7) (leaf 5)) (ask 12 (leaf 5) (leaf 3))) (leaf 3))

def part4_2574 : Tree :=
  (ask 81 (ask 144 (ask 165 (leaf 7) (leaf 5)) (ask 3 (leaf 5) (leaf 3))) (leaf 3))

def part4_2575 : Tree :=
  (ask 10 (ask 40 (leaf 3) (ask 3 (leaf 5) (leaf 3))) (ask 2 (leaf 5) (ask 8 (leaf 5) (leaf 3))))

def part4_2576 : Tree :=
  (ask 27 (leaf 5) (ask 3 (leaf 5) (ask 1 (leaf 3) (leaf 2))))

def part4_2577 : Tree :=
  (ask 60 (ask 109 (ask 3 (ask 59 part4_2563 part4_2564) (ask 52 part4_2566 part4_2567)) (ask 74 (ask 179 part4_2568 part4_2569) (ask 144 part4_2570 (leaf 5)))) (ask 95 (ask 207 (ask 144 part4_2571 part4_2572) (ask 81 part4_2573 (leaf 3))) (ask 25 (ask 200 part4_2574 part4_2575) (ask 10 part4_2576 (leaf 5)))))

def part4_2578 : Tree :=
  (ask 74 (ask 60 (ask 46 (ask 109 (leaf 7) part4_447) (ask 151 (leaf 7) (leaf 5))) (ask 165 (leaf 7) (ask 6 (leaf 5) (leaf 3)))) (ask 109 (ask 144 (leaf 7) (leaf 5)) (leaf 5)))

def part4_2579 : Tree :=
  (ask 60 (ask 179 (ask 25 (leaf 7) (leaf 5)) (ask 41 (leaf 5) (ask 3 (leaf 3) (leaf 2)))) (leaf 5))

def part4_2580 : Tree :=
  (ask 123 (ask 60 (ask 46 (ask 74 (leaf 7) (leaf 5)) (leaf 5)) (ask 12 (leaf 5) (leaf 3))) (ask 1 (leaf 3) (ask 5 (leaf 3) (leaf 2))))

def part4_2581 : Tree :=
  (ask 17 (ask 3 (leaf 5) (ask 33 (leaf 5) (ask 1 (leaf 3) (leaf 2)))) (ask 27 (ask 3 (leaf 5) (leaf 2)) (leaf 2)))

def part4_2582 : Tree :=
  (ask 81 (ask 74 (ask 25 (ask 88 (leaf 7) (leaf 5)) (leaf 5)) (ask 26 (leaf 5) (leaf 3))) (ask 27 (leaf 5) (ask 1 (leaf 3) (leaf 2))))

def part4_2583 : Tree :=
  (ask 1 (ask 13 (leaf 3) (ask 19 (leaf 3) (leaf 2))) (ask 13 (ask 19 (leaf 3) (leaf 2)) (leaf 2)))

def part4_2584 : Tree :=
  (ask 13 (ask 19 (leaf 3) (leaf 2)) (leaf 2))

def part4_2585 : Tree :=
  (ask 31 (ask 15 (ask 29 (ask 46 (leaf 7) (leaf 5)) (ask 5 (leaf 5) (leaf 3))) (ask 3 (leaf 5) (leaf 3))) (leaf 5))

def part4_2586 : Tree :=
  (ask 31 (leaf 3) (ask 73 (ask 2 (leaf 5) (leaf 3)) (ask 15 (leaf 7) (leaf 2))))

def part4_2587 : Tree :=
  (ask 8 (ask 17 (leaf 5) (leaf 3)) (leaf 3))

def part4_2588 : Tree :=
  (ask 158 (ask 43 (ask 2 (leaf 5) (leaf 3)) (ask 25 (leaf 7) (leaf 2))) (leaf 3))

def part4_2589 : Tree :=
  (ask 37 (ask 17 (leaf 5) (ask 23 (leaf 5) (ask 13 (leaf 3) (leaf 2)))) (ask 3 (ask 17 (leaf 5) (leaf 2)) (leaf 2)))

def part4_2590 : Tree :=
  (ask 17 (leaf 5) (ask 23 (leaf 5) (ask 13 (leaf 3) (leaf 2))))

def part4_2591 : Tree :=
  (ask 116 (ask 53 (ask 81 (ask 95 part4_2578 part4_2579) (ask 151 part4_2580 part4_2581)) (ask 67 (ask 137 part4_2582 part4_2583) (ask 1 part4_2584 (leaf 2)))) (ask 1 (ask 32 (ask 17 part4_2585 part4_2586) (ask 2 part4_2587 (leaf 3))) (ask 46 (ask 151 part4_2588 part4_2589) (ask 16 part4_2590 (leaf 5)))))

def part4_2592 : Tree :=
  (ask 26 (leaf 7) (ask 61 (leaf 7) (leaf 5)))

def part4_2593 : Tree :=
  (ask 158 (ask 33 (ask 5 (ask 19 part4_2592 part4_194) (ask 40 (leaf 7) (leaf 5))) (ask 123 (leaf 7) (ask 6 (leaf 5) (leaf 3)))) (ask 33 (ask 68 (leaf 7) (leaf 5)) (leaf 5)))

def part4_2594 : Tree :=
  (ask 54 (ask 68 (ask 19 (leaf 7) (leaf 5)) (ask 5 (leaf 5) (leaf 3))) (leaf 5))

def part4_2595 : Tree :=
  (ask 26 (ask 21 (ask 14 (ask 33 (leaf 7) (leaf 5)) (leaf 5)) (ask 15 (leaf 5) (ask 5 (leaf 3) (leaf 2)))) (leaf 5))

def part4_2596 : Tree :=
  (ask 75 (ask 96 (leaf 7) (ask 15 (leaf 5) (leaf 3))) (leaf 3))

def part4_2597 : Tree :=
  (ask 90 (ask 11 (ask 5 (ask 13 part4_446 (leaf 5)) (leaf 5)) (leaf 5)) (ask 42 (leaf 5) (ask 57 (leaf 5) (leaf 3))))

def part4_2598 : Tree :=
  (ask 207 (ask 75 (leaf 7) (ask 42 (leaf 5) (leaf 3))) (leaf 3))

def part4_2599 : Tree :=
  (ask 42 (ask 57 (leaf 5) (leaf 3)) (leaf 3))

def part4_2600 : Tree :=
  (ask 117 (ask 33 (ask 5 (ask 19 part4_864 (leaf 5)) (leaf 5)) (ask 27 (leaf 5) (leaf 3))) (leaf 3))

def part4_2601 : Tree :=
  (ask 13 (ask 28 (leaf 3) (ask 2 (leaf 5) (leaf 3))) (ask 2 (leaf 5) (ask 17 (leaf 5) (leaf 3))))

def part4_2602 : Tree :=
  (ask 57 (leaf 5) (ask 87 (leaf 5) (ask 1 (leaf 3) (leaf 2))))

def part4_2603 : Tree :=
  (ask 73 (leaf 3) (ask 17 (leaf 5) (ask 1 (leaf 3) (leaf 2))))

def part4_2604 : Tree :=
  (ask 37 (ask 17 (leaf 5) (ask 77 (leaf 5) (ask 1 (leaf 3) (leaf 2)))) (ask 17 (ask 27 (leaf 5) (leaf 2)) (leaf 2)))

def part4_2605 : Tree :=
  (ask 53 (ask 60 (ask 81 (ask 74 part4_2593 part4_2594) (ask 42 part4_2595 part4_2596)) (ask 117 (ask 27 part4_2597 part4_2598) (ask 27 part4_2599 (leaf 3)))) (ask 47 (ask 103 (ask 68 part4_2600 part4_2601) (ask 27 (leaf 5) part4_2602)) (ask 13 (ask 43 (leaf 3) part4_2603) (ask 43 part4_2603 part4_2604))))

def part4_2606 : Tree :=
  (ask 53 (ask 60 (ask 74 (leaf 7) (leaf 5)) (ask 3 (leaf 5) (leaf 3))) (ask 2 (leaf 5) (leaf 3)))

def part4_2607 : Tree :=
  (ask 60 (ask 81 (leaf 7) (leaf 3)) (leaf 3))

def part4_2608 : Tree :=
  (ask 123 (leaf 7) (ask 47 (ask 27 (leaf 5) (leaf 3)) (leaf 7)))

def part4_2609 : Tree :=
  (ask 32 (ask 123 (leaf 7) (ask 27 (leaf 5) (leaf 3))) (leaf 3))

def part4_2610 : Tree :=
  (ask 13 (leaf 3) (ask 19 (leaf 3) (leaf 2)))

def part4_2611 : Tree :=
  (ask 9 (ask 24 (leaf 5) (leaf 3)) (leaf 3))

def part4_2612 : Tree :=
  (ask 5 (ask 15 (leaf 5) (leaf 3)) (ask 61 (ask 6 (leaf 5) (leaf 3)) (ask 47 (leaf 5) (leaf 7))))

def part4_2613 : Tree :=
  (ask 207 (ask 103 (ask 81 (ask 186 part4_2606 part4_1245) (ask 27 part4_2599 (leaf 3))) (ask 53 (ask 208 part4_2607 part4_2608) (ask 47 part4_1394 part4_2609))) (ask 103 (leaf 3) (ask 208 (ask 1 (leaf 3) part4_2610) (ask 19 part4_2611 part4_2612))))

def part4_2614 : Tree :=
  (ask 59 (ask 66 (ask 10 (ask 52 (leaf 7) part4_352) (ask 80 (leaf 7) (leaf 5))) (ask 171 (leaf 7) (ask 12 (leaf 5) (leaf 3)))) (ask 164 (leaf 7) (ask 2 (leaf 5) (leaf 3))))

def part4_2615 : Tree :=
  (ask 66 (ask 101 (leaf 7) (leaf 5)) (leaf 5))

def part4_2616 : Tree :=
  (ask 87 (ask 66 (ask 10 (leaf 7) (leaf 5)) (ask 9 (leaf 5) (leaf 3))) (leaf 3))

def part4_2617 : Tree :=
  (ask 18 (leaf 5) (ask 9 (leaf 5) (leaf 3)))

def part4_2618 : Tree :=
  (ask 101 (ask 10 (ask 52 (leaf 7) (leaf 5)) (leaf 5)) (ask 23 (leaf 5) (ask 9 (leaf 3) (leaf 2))))

def part4_2619 : Tree :=
  (ask 37 (leaf 3) (ask 9 (leaf 5) (leaf 3)))

def part4_2620 : Tree :=
  (ask 8 (leaf 5) (ask 14 (leaf 5) (leaf 3)))

def part4_2621 : Tree :=
  (ask 5 (ask 21 (ask 12 (ask 14 (leaf 7) (leaf 5)) (leaf 5)) (ask 15 (leaf 5) (leaf 3))) (ask 8 (leaf 5) (leaf 3)))

def part4_2622 : Tree :=
  (ask 8 (leaf 5) (ask 18 (leaf 5) (leaf 2)))

def part4_2623 : Tree :=
  (ask 59 (ask 12 (leaf 7) (leaf 3)) (ask 8 (leaf 5) (leaf 3)))

def part4_2624 : Tree :=
  (ask 59 (ask 45 (leaf 7) (leaf 3)) (ask 18 (leaf 5) (leaf 3)))

def part4_2625 : Tree :=
  (ask 24 (ask 17 (ask 45 (ask 31 part4_2614 part4_2615) (ask 80 part4_2616 part4_2617)) (ask 192 (ask 164 part4_2618 (leaf 3)) (ask 22 part4_2619 part4_2620))) (ask 33 (ask 63 (ask 94 part4_2621 part4_2622) (ask 138 part4_2623 (leaf 3))) (ask 19 (leaf 3) (ask 124 (leaf 3) part4_2624))))

def part4_2626 : Tree :=
  (ask 17 (ask 66 (ask 38 (leaf 7) (leaf 5)) (ask 9 (leaf 5) (leaf 3))) (ask 14 (leaf 5) (leaf 3)))

def part4_2627 : Tree :=
  (ask 22 (leaf 3) (ask 28 (leaf 3) (leaf 2)))

def part4_2628 : Tree :=
  (ask 12 (leaf 5) (ask 16 (leaf 3) (leaf 2)))

def part4_2629 : Tree :=
  (ask 24 (leaf 5) (ask 16 (leaf 3) (leaf 2)))

def part4_2630 : Tree :=
  (ask 31 (ask 6 (leaf 5) (ask 16 (leaf 3) (leaf 2))) (ask 38 (ask 18 (leaf 5) (leaf 3)) (leaf 7)))

def part4_2631 : Tree :=
  (ask 10 (ask 45 (ask 150 (ask 24 part4_2626 part4_1975) (ask 16 (leaf 3) part4_2627)) (leaf 3)) (ask 52 (ask 40 (leaf 3) (ask 70 (leaf 3) part4_2628)) (ask 94 (ask 22 (leaf 3) part4_2629) (ask 45 (leaf 2) part4_2630))))

def part4_2632 : Tree :=
  (ask 20 (ask 48 (ask 34 (leaf 7) (leaf 5)) (ask 15 (leaf 5) (leaf 3))) (ask 2 (leaf 5) (leaf 3)))

def part4_2633 : Tree :=
  (ask 36 (ask 51 (leaf 5) (leaf 3)) (leaf 3))

def part4_2634 : Tree :=
  (ask 16 (leaf 3) (ask 22 (leaf 3) (ask 28 (leaf 3) (leaf 2))))

def part4_2635 : Tree :=
  (ask 18 (ask 33 (ask 48 (leaf 5) (leaf 3)) (leaf 3)) (leaf 3))

def part4_2636 : Tree :=
  (ask 118 (leaf 3) (ask 20 (ask 15 (leaf 5) (leaf 3)) (ask 34 (ask 9 (leaf 5) (leaf 3)) (ask 27 (leaf 5) (leaf 7)))))

def part4_2637 : Tree :=
  (ask 6 (ask 111 (ask 27 (ask 132 part4_2632 (leaf 3)) (ask 21 part4_2633 (leaf 3))) (ask 1 (leaf 3) (ask 13 (leaf 3) part4_2053))) (ask 76 (leaf 3) (ask 181 (ask 10 (leaf 3) part4_2634) (ask 13 part4_2635 part4_2636))))

def part4_2638 : Tree :=
  (ask 103 (leaf 3) (ask 21 (leaf 5) (ask 1 (leaf 3) (leaf 2))))

def part4_2639 : Tree :=
  (ask 61 (leaf 3) (ask 15 (leaf 5) (ask 13 (leaf 3) (leaf 2))))

def part4_2640 : Tree :=
  (ask 1 (leaf 3) (ask 27 (leaf 5) (ask 13 (leaf 3) (leaf 2))))

def part4_2641 : Tree :=
  (ask 66 (leaf 2) (ask 94 (ask 1 (leaf 3) (ask 9 (leaf 5) (leaf 2))) (ask 17 (leaf 3) (leaf 7))))

def part4_2642 : Tree :=
  (ask 111 (ask 83 (ask 27 (leaf 7) (leaf 3)) (ask 21 (leaf 5) (leaf 3))) (leaf 3))

def part4_2643 : Tree :=
  (ask 21 (ask 98 (ask 42 (leaf 7) (leaf 3)) (ask 6 (leaf 5) (leaf 3))) (leaf 3))

def part4_2644 : Tree :=
  (ask 101 (ask 6 (leaf 5) (ask 21 (leaf 5) (leaf 3))) (ask 43 (ask 15 (leaf 7) (leaf 3)) (ask 18 (leaf 7) (ask 23 (leaf 7) part4_6))))

def part4_2645 : Tree :=
  (ask 15 (ask 30 (leaf 5) (ask 45 (leaf 5) (leaf 3))) (ask 30 (ask 45 (leaf 5) (leaf 3)) (leaf 3)))

def part4_2646 : Tree :=
  (ask 136 (ask 1 (leaf 3) (ask 13 (leaf 3) (leaf 2))) (ask 52 (ask 12 (leaf 5) (leaf 3)) (ask 24 (leaf 5) (ask 45 (leaf 5) (leaf 7)))))

def part4_2647 : Tree :=
  (ask 52 (ask 12 (leaf 5) (ask 27 (leaf 5) (leaf 3))) (ask 38 (leaf 3) (ask 59 (ask 9 (leaf 5) (leaf 3)) (ask 87 (leaf 5) (leaf 7)))))

def part4_2648 : Tree :=
  (ask 66 (ask 101 (leaf 5) (leaf 7)) (leaf 7))

def part4_2649 : Tree :=
  (ask 24 (ask 59 (leaf 5) (ask 94 (leaf 5) (leaf 7))) (ask 52 (ask 157 (ask 12 (leaf 5) (leaf 3)) (leaf 7)) (ask 59 (ask 164 part4_387 (leaf 7)) (ask 45 part4_2282 part4_2648))))

def part4_2650 : Tree :=
  (ask 178 (ask 31 (ask 13 (leaf 3) (ask 43 (leaf 3) part4_2638)) (ask 115 (ask 1 (leaf 3) part4_2639) (ask 157 part4_2640 part4_2641))) (ask 31 (ask 13 (ask 6 part4_2642 (leaf 3)) (ask 28 part4_2643 part4_2644)) (ask 10 (ask 185 part4_2645 part4_2646) (ask 17 part4_2647 part4_2649))))

def part4_2651 : Tree :=
  (ask 39 (ask 18 (ask 11 (ask 25 part4_2447 part4_2462) (ask 81 part4_2484 part4_2498)) (ask 53 (ask 144 part4_2524 part4_2537) (ask 28 part4_2549 part4_2560))) (ask 102 (ask 18 (ask 11 part4_2577 part4_2591) (ask 12 part4_2605 part4_2613)) (ask 3 (ask 108 part4_2625 part4_2631) (ask 73 part4_2637 part4_2650))))

def part4_2652 : Tree :=
  (ask 11 (ask 33 (ask 45 (leaf 7) (ask 80 (leaf 7) (leaf 5))) (ask 68 (leaf 7) (leaf 5))) (ask 46 (leaf 7) (leaf 5)))

def part4_2653 : Tree :=
  (ask 22 (ask 27 (ask 42 (ask 19 part4_2652 part4_194) (leaf 7)) (leaf 7)) (leaf 7))

def part4_2654 : Tree :=
  (ask 110 (leaf 7) (ask 2 (leaf 5) (leaf 3)))

def part4_2655 : Tree :=
  (ask 3 (ask 5 (ask 17 (ask 2 part4_2653 (leaf 7)) (ask 52 (leaf 7) part4_352)) (ask 45 (ask 80 (leaf 7) part4_2654) (ask 40 part4_65 (leaf 5)))) (ask 68 (ask 45 (ask 38 (leaf 7) part4_728) (ask 75 (leaf 7) part4_1002)) (ask 33 (ask 38 (leaf 7) (leaf 5)) (leaf 5))))

def part4_2656 : Tree :=
  (ask 138 (ask 131 (ask 60 (ask 61 (leaf 7) part4_10) (ask 165 (leaf 7) part4_211)) (ask 61 (ask 96 (leaf 7) (leaf 5)) (leaf 5))) (ask 75 (ask 96 (ask 33 (leaf 7) (leaf 5)) (ask 24 (leaf 5) part4_1551)) (leaf 3)))

def part4_2657 : Tree :=
  (ask 103 (ask 3 (ask 31 (ask 5 (leaf 7) part4_181) (ask 66 (leaf 7) (leaf 5))) (ask 18 (leaf 7) (ask 6 (leaf 5) (leaf 3)))) (ask 3 (ask 33 (leaf 7) (leaf 5)) (leaf 5)))

def part4_2658 : Tree :=
  (ask 3 (ask 18 (ask 33 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5))

def part4_2659 : Tree :=
  (ask 6 (leaf 7) (leaf 5))

def part4_2660 : Tree :=
  (ask 116 (ask 18 (ask 3 (ask 31 (leaf 7) part4_2659) (ask 13 (leaf 7) (leaf 5))) (ask 3 (ask 13 (leaf 7) (leaf 5)) (leaf 5))) (ask 111 (ask 38 (ask 6 (leaf 7) (leaf 5)) (ask 2 (leaf 5) part4_623)) (leaf 5)))

def part4_2661 : Tree :=
  (ask 132 (ask 59 (ask 38 (ask 31 part4_501 (leaf 5)) (ask 2 (leaf 5) part4_623)) (leaf 3)) (ask 18 (ask 32 (leaf 7) (ask 38 (leaf 7) part4_623)) (ask 24 (ask 38 (leaf 7) (leaf 2)) (leaf 2))))

def part4_2662 : Tree :=
  (ask 151 (ask 38 (ask 66 (leaf 7) (ask 3 (leaf 5) (leaf 3))) (ask 20 (leaf 5) (ask 16 (leaf 3) (leaf 2)))) (leaf 5))

def part4_2663 : Tree :=
  (ask 17 (ask 101 (ask 3 (ask 31 part4_353 part4_330) (ask 108 (leaf 7) part4_211)) (ask 31 (ask 66 (leaf 7) (leaf 5)) (leaf 5))) (ask 102 (ask 11 (ask 32 (leaf 7) (leaf 5)) (ask 8 (leaf 5) (leaf 3))) (leaf 5)))

def part4_2664 : Tree :=
  (ask 30 (ask 23 (ask 3 (ask 2 part4_896 (leaf 5)) (ask 9 (leaf 5) (leaf 3))) (leaf 5)) (ask 58 (leaf 3) (ask 38 (ask 3 (leaf 7) (leaf 3)) (ask 20 (leaf 5) (leaf 2)))))

def part4_2665 : Tree :=
  (ask 3 (ask 158 (ask 66 (ask 32 part4_501 (leaf 5)) (ask 18 (leaf 5) part4_1551)) (leaf 2)) (ask 28 (leaf 3) (ask 24 (leaf 5) (ask 2 (leaf 3) (leaf 2)))))

def part4_2666 : Tree :=
  (ask 16 (leaf 3) (ask 22 (leaf 3) (ask 2 (leaf 3) (leaf 2))))

def part4_2667 : Tree :=
  (ask 17 (leaf 7) (leaf 5))

def part4_2668 : Tree :=
  (ask 16 (leaf 3) (leaf 2))

def part4_2669 : Tree :=
  (ask 40 (ask 129 (ask 66 (ask 3 part4_2667 (leaf 5)) (ask 24 (leaf 5) part4_1551)) (leaf 3)) (ask 46 (ask 18 (leaf 7) (ask 24 (leaf 7) part4_2668)) (ask 24 (ask 38 (leaf 7) (leaf 2)) (leaf 2))))

def part4_2670 : Tree :=
  (ask 18 (leaf 7) (ask 60 (leaf 7) (ask 24 (leaf 7) (ask 2 (leaf 3) (leaf 2)))))

def part4_2671 : Tree :=
  (ask 88 (ask 18 (leaf 7) (ask 24 (leaf 7) (ask 16 (leaf 3) (leaf 2)))) (ask 24 (ask 18 (leaf 7) (leaf 2)) (leaf 2)))

def part4_2672 : Tree :=
  (ask 18 (ask 24 (ask 32 (leaf 7) (leaf 2)) (leaf 2)) (leaf 2))

def part4_2673 : Tree :=
  (ask 12 (ask 26 (ask 193 (ask 66 part4_2655 part4_2656) (ask 53 part4_2657 part4_2658)) (ask 81 (ask 20 part4_2660 part4_2661) (ask 31 part4_2662 (leaf 5)))) (ask 124 (ask 60 (ask 18 part4_2663 part4_2664) (ask 129 part4_2665 part4_2666)) (ask 74 (ask 5 part4_2669 part4_2670) (ask 46 part4_2671 part4_2672))))

def part4_2674 : Tree :=
  (ask 66 (ask 11 (ask 18 (ask 74 (leaf 7) part4_450) (ask 53 (leaf 7) (leaf 5))) (ask 101 (leaf 7) (ask 8 (leaf 5) (leaf 3)))) (ask 11 (ask 46 (leaf 7) (leaf 5)) (leaf 5)))

def part4_2675 : Tree :=
  (ask 53 (ask 18 (ask 11 (leaf 7) (leaf 5)) (ask 9 (leaf 5) (leaf 3))) (leaf 5))

def part4_2676 : Tree :=
  (ask 29 (ask 18 (ask 1 (ask 59 (leaf 7) (leaf 5)) (leaf 5)) (ask 12 (leaf 5) (ask 2 (leaf 3) (leaf 2)))) (leaf 5))

def part4_2677 : Tree :=
  (ask 60 (ask 129 (leaf 7) (ask 12 (leaf 5) (leaf 3))) (leaf 3))

def part4_2678 : Tree :=
  (ask 38 (ask 102 (ask 11 (ask 24 (leaf 7) (leaf 5)) (leaf 5)) (ask 18 (leaf 5) (ask 2 (leaf 3) (leaf 2)))) (leaf 2))

def part4_2679 : Tree :=
  (ask 28 (leaf 3) (ask 30 (leaf 5) (ask 2 (leaf 3) (leaf 2))))

def part4_2680 : Tree :=
  (ask 22 (leaf 3) (ask 2 (leaf 3) (leaf 2)))

def part4_2681 : Tree :=
  (ask 60 (ask 11 (ask 74 (leaf 7) (leaf 5)) (leaf 5)) (ask 3 (leaf 5) (leaf 3)))

def part4_2682 : Tree :=
  (ask 45 (ask 192 (ask 24 (ask 3 part4_2674 part4_2675) (ask 15 part4_2676 part4_2677)) (ask 165 (ask 3 part4_2678 part4_2679) (ask 16 (leaf 3) part4_2680))) (ask 207 (ask 102 (ask 18 part4_2681 part4_968) (ask 16 (leaf 3) part4_2680)) (leaf 3)))

def part4_2683 : Tree :=
  (ask 11 (ask 46 (ask 53 (ask 200 (leaf 7) part4_457) (ask 88 (leaf 7) (leaf 5))) (ask 88 (ask 81 (leaf 7) (leaf 5)) (ask 2 (leaf 3) (leaf 2)))) (ask 46 (ask 81 (leaf 7) (leaf 5)) (leaf 5)))

def part4_2684 : Tree :=
  (ask 200 (ask 46 (ask 1 (ask 15 (leaf 7) (leaf 5)) (leaf 7)) (ask 8 (leaf 5) (leaf 2))) (ask 2 (ask 14 (leaf 5) (ask 8 (leaf 5) (leaf 2))) (ask 8 (ask 12 (leaf 5) (leaf 2)) (leaf 2))))

def part4_2685 : Tree :=
  (ask 3 (ask 74 (ask 11 (ask 60 (leaf 7) (leaf 5)) (leaf 5)) (ask 2 (leaf 5) (ask 16 (leaf 3) (leaf 2)))) (leaf 7))

def part4_2686 : Tree :=
  (ask 32 (ask 59 (ask 46 (ask 53 part4_596 (leaf 5)) (ask 2 (leaf 5) (leaf 2))) (leaf 7)) (ask 46 (ask 60 (leaf 7) (leaf 2)) (leaf 2)))

def part4_2687 : Tree :=
  (ask 24 (leaf 5) (ask 88 (ask 39 (leaf 7) (leaf 3)) (ask 14 (leaf 5) (leaf 2))))

def part4_2688 : Tree :=
  (ask 172 (ask 88 (leaf 7) (ask 2 (leaf 5) (leaf 2))) (leaf 2))

def part4_2689 : Tree :=
  (ask 18 (ask 11 (ask 1 (ask 15 (leaf 7) (leaf 5)) (leaf 7)) (leaf 5)) (ask 9 (leaf 5) (leaf 3)))

def part4_2690 : Tree :=
  (ask 12 (leaf 5) (ask 24 (leaf 5) (ask 16 (leaf 3) (leaf 2))))

def part4_2691 : Tree :=
  (ask 39 (ask 52 (ask 9 (leaf 5) (leaf 3)) (leaf 7)) (leaf 3))

def part4_2692 : Tree :=
  (ask 12 (leaf 5) (ask 14 (leaf 5) (leaf 2)))

def part4_2693 : Tree :=
  (ask 34 (ask 52 (ask 9 (leaf 5) (leaf 3)) (ask 18 (leaf 7) (leaf 2))) (leaf 2))

def part4_2694 : Tree :=
  (ask 24 (leaf 5) (ask 60 (leaf 7) (ask 2 (leaf 5) (leaf 2))))

def part4_2695 : Tree :=
  (ask 165 (ask 18 (ask 59 (ask 60 part4_2683 part4_2684) (ask 73 part4_2685 (leaf 7))) (ask 74 (ask 123 part4_2686 part4_2687) (ask 32 part4_2688 (leaf 2)))) (ask 200 (ask 60 (ask 94 part4_2689 (leaf 7)) (ask 87 part4_2690 part4_2691)) (ask 192 (ask 2 (leaf 5) part4_2692) (ask 55 part4_2693 part4_2694))))

def part4_2696 : Tree :=
  (ask 46 (ask 18 (ask 60 (leaf 7) (leaf 5)) (ask 12 (leaf 5) (ask 16 (leaf 3) (leaf 2)))) (leaf 2))

def part4_2697 : Tree :=
  (ask 26 (leaf 3) (ask 12 (leaf 5) (ask 16 (leaf 3) (leaf 2))))

def part4_2698 : Tree :=
  (ask 34 (ask 24 (leaf 5) (ask 2 (leaf 3) (leaf 2))) (leaf 2))

def part4_2699 : Tree :=
  (ask 28 (ask 34 (leaf 3) (leaf 2)) (leaf 2))

def part4_2700 : Tree :=
  (ask 20 (ask 9 (ask 24 (leaf 5) (leaf 3)) (leaf 3)) (ask 24 (leaf 5) (ask 54 (leaf 5) (ask 2 (leaf 3) (leaf 2)))))

def part4_2701 : Tree :=
  (ask 74 (ask 200 (ask 18 (leaf 7) (leaf 3)) (ask 14 (leaf 5) (leaf 2))) (ask 16 (ask 22 (leaf 3) (leaf 2)) (leaf 2)))

def part4_2702 : Tree :=
  (ask 40 (leaf 3) (ask 24 (leaf 5) (ask 2 (leaf 3) (leaf 2))))

def part4_2703 : Tree :=
  (ask 88 (ask 178 (ask 18 (leaf 5) (leaf 3)) (ask 18 (leaf 7) (leaf 2))) (ask 2 (ask 8 (leaf 3) (leaf 2)) (leaf 2)))

def part4_2704 : Tree :=
  (ask 32 (ask 18 (leaf 7) (ask 60 (leaf 7) (ask 2 (leaf 3) (leaf 2)))) (ask 18 (ask 46 (leaf 7) (leaf 2)) (leaf 2)))

def part4_2705 : Tree :=
  (ask 185 (ask 2 (leaf 3) (ask 8 (leaf 3) (leaf 2))) (ask 17 (ask 12 (leaf 5) (leaf 3)) (ask 31 (ask 6 (leaf 5) (leaf 3)) (ask 24 (leaf 5) (leaf 7)))))

def part4_2706 : Tree :=
  (ask 45 (ask 74 (ask 32 (ask 81 part4_2696 part4_2697) (ask 14 part4_2698 (leaf 2))) (ask 16 (ask 22 part4_2699 (leaf 2)) (leaf 2))) (ask 94 (ask 39 (ask 164 part4_2700 part4_2701) (ask 9 part4_2702 (leaf 3))) (ask 3 (ask 158 part4_2703 (leaf 2)) (ask 165 part4_2704 part4_2705))))

def part4_2707 : Tree :=
  (ask 150 (ask 80 (ask 3 (ask 31 (leaf 7) part4_1527) (ask 73 (leaf 7) (leaf 5))) (ask 185 (leaf 7) (ask 8 (leaf 5) (leaf 3)))) (ask 80 (ask 115 (leaf 7) (leaf 5)) (leaf 5)))

def part4_2708 : Tree :=
  (ask 101 (ask 150 (ask 31 (leaf 7) (leaf 5)) (ask 3 (leaf 5) (leaf 3))) (leaf 5))

def part4_2709 : Tree :=
  (ask 17 (ask 80 (ask 31 (ask 73 (leaf 7) (leaf 5)) (leaf 5)) (ask 14 (leaf 5) (leaf 3))) (leaf 3))

def part4_2710 : Tree :=
  (ask 17 (ask 3 (ask 31 (ask 80 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5)) (ask 14 (leaf 5) (leaf 3)))

def part4_2711 : Tree :=
  (ask 16 (leaf 3) (ask 6 (leaf 3) (leaf 2)))

def part4_2712 : Tree :=
  (ask 100 (ask 6 (ask 20 (ask 3 (leaf 7) (leaf 5)) (ask 2 (leaf 5) (leaf 3))) (ask 12 (leaf 5) (leaf 3))) (leaf 5))

def part4_2713 : Tree :=
  (ask 27 (ask 20 (ask 3 (leaf 7) (leaf 3)) (ask 2 (leaf 5) (leaf 3))) (leaf 3))

def part4_2714 : Tree :=
  (ask 29 (leaf 5) (ask 2 (leaf 5) (leaf 3)))

def part4_2715 : Tree :=
  (ask 87 (ask 80 (leaf 7) (ask 14 (leaf 5) (leaf 3))) (leaf 3))

def part4_2716 : Tree :=
  (ask 40 (ask 9 (leaf 5) (ask 1 (leaf 3) (leaf 2))) (leaf 5))

def part4_2717 : Tree :=
  (ask 45 (ask 122 (ask 38 (ask 66 part4_2707 part4_2708) (ask 3 part4_2709 part4_1129)) (ask 59 (ask 164 part4_2710 part4_2711) (leaf 3))) (ask 55 (ask 59 (ask 9 part4_2712 part4_2713) (ask 40 (leaf 3) part4_944)) (ask 69 (ask 14 (leaf 5) part4_2714) (ask 115 part4_2715 part4_2716))))

def part4_2718 : Tree :=
  (ask 38 (ask 66 (ask 80 (leaf 7) (leaf 5)) (ask 3 (leaf 5) (leaf 3))) (ask 14 (leaf 5) (ask 16 (leaf 3) (leaf 2))))

def part4_2719 : Tree :=
  (ask 2 (ask 12 (leaf 5) (leaf 2)) (leaf 2))

def part4_2720 : Tree :=
  (ask 12 (leaf 5) (ask 42 (leaf 5) (ask 16 (leaf 3) (leaf 2))))

def part4_2721 : Tree :=
  (ask 28 (leaf 3) (ask 34 (leaf 3) (leaf 2)))

def part4_2722 : Tree :=
  (ask 6 (ask 11 (leaf 5) (leaf 3)) (leaf 3))

def part4_2723 : Tree :=
  (ask 52 (ask 2 (leaf 5) (leaf 3)) (ask 3 (leaf 5) (ask 59 (leaf 5) (leaf 7))))

def part4_2724 : Tree :=
  (ask 17 (ask 87 (ask 45 (ask 94 part4_2718 part4_2719) (ask 40 part4_968 part4_2720)) (ask 40 (leaf 3) (ask 70 (leaf 3) part4_2628))) (ask 115 (ask 16 (leaf 3) (ask 22 (leaf 3) part4_2721)) (ask 31 (ask 40 (leaf 3) part4_2722) (ask 136 (leaf 3) part4_2723))))

def part4_2725 : Tree :=
  (ask 100 (ask 5 (ask 6 (ask 23 (leaf 7) (leaf 5)) (ask 9 (leaf 5) (leaf 3))) (ask 14 (leaf 5) (leaf 3))) (leaf 5))

def part4_2726 : Tree :=
  (ask 100 (leaf 3) (ask 184 (ask 14 (leaf 5) (leaf 3)) (ask 12 (leaf 7) (leaf 2))))

def part4_2727 : Tree :=
  (ask 9 (ask 2 (leaf 5) (leaf 3)) (leaf 3))

def part4_2728 : Tree :=
  (ask 32 (leaf 5) (ask 14 (leaf 5) (ask 16 (leaf 3) (leaf 2))))

def part4_2729 : Tree :=
  (ask 27 (ask 124 (ask 2 (leaf 5) (leaf 3)) (ask 6 (leaf 7) (leaf 2))) (leaf 3))

def part4_2730 : Tree :=
  (ask 15 (ask 2 (ask 14 (leaf 5) (leaf 2)) (leaf 2)) (ask 85 (ask 24 (leaf 5) (ask 16 (leaf 3) (leaf 2))) (leaf 5)))

def part4_2731 : Tree :=
  (ask 27 (leaf 5) (ask 9 (leaf 5) (leaf 3)))

def part4_2732 : Tree :=
  (ask 2 (leaf 5) (ask 14 (leaf 5) (ask 16 (leaf 3) (leaf 2))))

def part4_2733 : Tree :=
  (ask 160 (leaf 3) (ask 13 (ask 8 (leaf 5) (leaf 3)) (ask 6 (leaf 5) (ask 27 (leaf 5) part4_2369))))

def part4_2734 : Tree :=
  (ask 55 (ask 40 (ask 27 (ask 2 part4_2725 part4_2726) (ask 70 (leaf 3) part4_2727)) (ask 12 (ask 2 (leaf 5) part4_2728) (ask 160 part4_2729 part4_2730))) (ask 62 (ask 40 (ask 12 (leaf 5) part4_2731) (leaf 5)) (ask 167 (ask 85 part4_2732 (leaf 5)) (ask 69 part4_2077 part4_2733))))

def part4_2735 : Tree :=
  (ask 34 (leaf 5) (ask 44 (leaf 5) (leaf 2)))

def part4_2736 : Tree :=
  (ask 34 (ask 44 (leaf 5) (leaf 2)) (leaf 2))

def part4_2737 : Tree :=
  (ask 54 (leaf 5) (ask 84 (leaf 5) (ask 16 (leaf 3) (leaf 2))))

def part4_2738 : Tree :=
  (ask 14 (ask 24 (leaf 5) (ask 34 (leaf 5) (leaf 2))) (ask 24 (ask 34 (leaf 5) (leaf 2)) (leaf 2)))

def part4_2739 : Tree :=
  (ask 17 (ask 12 (leaf 5) (ask 2 (leaf 3) (leaf 2))) (ask 3 (leaf 5) (ask 24 (leaf 5) (ask 31 (leaf 5) (leaf 7)))))

def part4_2740 : Tree :=
  (ask 6 (leaf 5) (ask 36 (leaf 5) (ask 22 (leaf 3) (leaf 2))))

def part4_2741 : Tree :=
  (ask 6 (ask 26 (leaf 5) (leaf 2)) (leaf 2))

def part4_2742 : Tree :=
  (ask 73 (ask 8 (leaf 5) (leaf 3)) (ask 17 (leaf 5) (ask 24 (leaf 5) (ask 66 (leaf 5) (leaf 7)))))

def part4_2743 : Tree :=
  (ask 87 (ask 2 (leaf 5) (ask 6 (leaf 3) (leaf 2))) (ask 24 (leaf 5) (ask 73 (leaf 5) (leaf 7))))

def part4_2744 : Tree :=
  (ask 24 (leaf 5) (ask 157 (ask 12 (leaf 5) (leaf 3)) (ask 129 (leaf 5) (leaf 7))))

def part4_2745 : Tree :=
  (ask 87 (ask 122 (leaf 5) (leaf 7)) (leaf 7))

def part4_2746 : Tree :=
  (ask 17 (ask 87 (leaf 5) (ask 122 (leaf 5) (leaf 7))) (ask 24 (ask 129 (leaf 5) (leaf 7)) (ask 38 (ask 73 (leaf 5) (leaf 7)) (ask 66 part4_2235 part4_2745))))

def part4_2747 : Tree :=
  (ask 59 (ask 45 (ask 14 (ask 24 part4_2735 part4_2736) (ask 24 part4_2736 (leaf 2))) (ask 94 (ask 24 (leaf 5) part4_2737) (ask 129 part4_2738 part4_2739))) (ask 31 (ask 101 (ask 16 part4_2740 part4_2741) (ask 115 part4_1240 part4_2742)) (ask 3 (ask 38 (leaf 5) part4_2743) (ask 94 part4_2744 part4_2746))))

def part4_2748 : Tree :=
  (ask 150 (ask 80 (ask 3 (ask 31 (leaf 7) part4_1527) (ask 73 (leaf 7) (leaf 5))) (ask 185 (leaf 7) (ask 8 (leaf 5) (leaf 3)))) (ask 80 (ask 185 (leaf 7) (leaf 5)) (leaf 5)))

def part4_2749 : Tree :=
  (ask 17 (ask 80 (ask 3 (ask 31 (leaf 7) (leaf 5)) (leaf 5)) (ask 14 (leaf 5) (leaf 3))) (leaf 3))

def part4_2750 : Tree :=
  (ask 2 (leaf 5) (ask 32 (leaf 5) (ask 16 (leaf 3) (leaf 2))))

def part4_2751 : Tree :=
  (ask 87 (ask 3 (ask 31 (ask 150 (leaf 7) (leaf 5)) (leaf 5)) (ask 9 (leaf 5) (leaf 3))) (leaf 3))

def part4_2752 : Tree :=
  (ask 9 (leaf 5) (ask 39 (leaf 5) (leaf 3)))

def part4_2753 : Tree :=
  (ask 55 (ask 70 (leaf 3) (ask 2 (leaf 5) (leaf 3))) (ask 2 (leaf 5) (ask 17 (leaf 5) (leaf 3))))

def part4_2754 : Tree :=
  (ask 55 (ask 2 (leaf 5) (ask 17 (leaf 5) (leaf 3))) (leaf 5))

def part4_2755 : Tree :=
  (ask 38 (ask 31 (ask 150 (leaf 7) (leaf 5)) (leaf 5)) (ask 2 (leaf 5) (leaf 2)))

def part4_2756 : Tree :=
  (ask 2 (ask 14 (leaf 5) (ask 34 (leaf 5) (leaf 2))) (ask 12 (ask 14 (leaf 5) (leaf 2)) (leaf 2)))

def part4_2757 : Tree :=
  (ask 10 (ask 45 (ask 38 (ask 66 part4_2748 part4_2708) (ask 108 part4_2749 part4_2750)) (ask 80 (ask 185 part4_2751 part4_2752) (ask 40 part4_2753 part4_2754))) (ask 45 (ask 185 (ask 80 part4_2755 part4_2756) (ask 15 part4_2750 (leaf 5))) (ask 55 (ask 85 part4_2720 (leaf 5)) (leaf 5))))

def part4_2758 : Tree :=
  (ask 135 (ask 16 (ask 23 (ask 100 (leaf 7) (leaf 5)) (leaf 5)) (ask 19 (leaf 5) (leaf 3))) (leaf 5))

def part4_2759 : Tree :=
  (ask 12 (leaf 5) (ask 9 (leaf 5) (ask 39 (leaf 5) (leaf 3))))

def part4_2760 : Tree :=
  (ask 17 (leaf 5) (ask 9 (leaf 5) (ask 19 (leaf 5) (leaf 2))))

def part4_2761 : Tree :=
  (ask 16 (ask 11 (leaf 5) (leaf 3)) (ask 23 (leaf 5) (ask 37 (leaf 5) (ask 79 (leaf 5) (leaf 7)))))

def part4_2762 : Tree :=
  (ask 2 (ask 170 (ask 65 (ask 30 part4_2758 part4_2759) (ask 10 part4_2760 (leaf 5))) (leaf 5)) (ask 44 (leaf 5) (ask 107 (ask 5 part4_2692 (leaf 5)) (ask 9 part4_2077 part4_2761))))

def part4_2763 : Tree :=
  (ask 117 (ask 33 (ask 19 (ask 26 part4_65 (leaf 5)) (leaf 5)) (ask 27 (leaf 5) (leaf 3))) (leaf 3))

def part4_2764 : Tree :=
  (ask 10 (ask 55 (leaf 3) (ask 2 (leaf 5) (leaf 3))) (ask 2 (leaf 5) (ask 17 (leaf 5) (leaf 3))))

def part4_2765 : Tree :=
  (ask 72 (leaf 5) (ask 102 (leaf 5) (ask 10 (leaf 3) (leaf 2))))

def part4_2766 : Tree :=
  (ask 57 (leaf 5) (ask 72 (leaf 5) (leaf 3)))

def part4_2767 : Tree :=
  (ask 27 (ask 42 (leaf 5) (leaf 3)) (leaf 3))

def part4_2768 : Tree :=
  (ask 42 (leaf 5) (ask 72 (leaf 5) (ask 16 (leaf 3) (leaf 2))))

def part4_2769 : Tree :=
  (ask 2 (leaf 5) (ask 22 (leaf 5) (ask 32 (leaf 5) (leaf 2))))

def part4_2770 : Tree :=
  (ask 22 (ask 72 (leaf 5) (ask 102 (leaf 5) (ask 10 (leaf 3) (leaf 2)))) (ask 2 (ask 32 (leaf 5) (leaf 2)) (leaf 2)))

def part4_2771 : Tree :=
  (ask 27 (ask 42 (leaf 5) (ask 57 (leaf 5) (leaf 3))) (ask 42 (ask 57 (leaf 5) (leaf 3)) (leaf 3)))

def part4_2772 : Tree :=
  (ask 82 (ask 27 (ask 42 (leaf 5) (leaf 3)) (leaf 3)) (ask 19 (ask 54 (leaf 5) (ask 10 (leaf 3) (leaf 2))) (ask 26 (leaf 5) (ask 33 (leaf 5) (leaf 7)))))

def part4_2773 : Tree :=
  (ask 12 (ask 145 (ask 40 (ask 5 part4_2763 part4_2764) (ask 42 (leaf 5) part4_2765)) (ask 27 (leaf 5) (ask 42 (leaf 5) part4_2766))) (ask 40 (ask 10 (ask 27 part4_2599 (leaf 3)) (ask 70 part4_2767 part4_2768)) (ask 117 (ask 42 part4_2769 part4_2770) (ask 152 part4_2771 part4_2772))))

def part4_2774 : Tree :=
  (ask 22 (leaf 5) (ask 32 (leaf 5) (leaf 2)))

def part4_2775 : Tree :=
  (ask 22 (ask 32 (leaf 5) (leaf 2)) (leaf 2))

def part4_2776 : Tree :=
  (ask 42 (leaf 5) (ask 72 (leaf 5) (ask 2 (leaf 3) (leaf 2))))

def part4_2777 : Tree :=
  (ask 2 (ask 12 (leaf 5) (ask 22 (leaf 5) (leaf 2))) (ask 12 (ask 22 (leaf 5) (leaf 2)) (leaf 2)))

def part4_2778 : Tree :=
  (ask 31 (ask 6 (leaf 5) (ask 10 (leaf 3) (leaf 2))) (ask 3 (leaf 5) (ask 59 (leaf 5) (ask 157 (leaf 5) (leaf 7)))))

def part4_2779 : Tree :=
  (ask 12 (leaf 5) (ask 42 (leaf 5) (ask 2 (leaf 3) (leaf 2))))

def part4_2780 : Tree :=
  (ask 31 (ask 6 (leaf 5) (ask 10 (leaf 3) (leaf 2))) (ask 59 (ask 9 (leaf 5) (leaf 3)) (ask 157 (leaf 5) (leaf 7))))

def part4_2781 : Tree :=
  (ask 6 (leaf 5) (ask 36 (leaf 5) (ask 10 (leaf 3) (leaf 2))))

def part4_2782 : Tree :=
  (ask 10 (leaf 3) (ask 73 (ask 3 (leaf 5) (leaf 3)) (ask 59 (leaf 5) (ask 66 (leaf 5) (leaf 7)))))

def part4_2783 : Tree :=
  (ask 3 (leaf 5) (ask 59 (ask 9 (leaf 5) (leaf 3)) (ask 73 (leaf 5) (leaf 7))))

def part4_2784 : Tree :=
  (ask 122 (ask 157 (leaf 5) (leaf 7)) (leaf 7))

def part4_2785 : Tree :=
  (ask 129 (ask 59 (leaf 5) (ask 94 (leaf 5) (leaf 7))) (ask 73 (ask 178 (ask 3 (leaf 5) (leaf 3)) (leaf 7)) (ask 59 (ask 94 (leaf 5) (leaf 7)) (ask 66 part4_2235 part4_2784))))

def part4_2786 : Tree :=
  (ask 87 (ask 45 (ask 2 (ask 12 part4_2774 part4_2775) (ask 12 part4_2775 (leaf 2))) (ask 122 (ask 12 (leaf 5) part4_2776) (ask 17 part4_2777 part4_2778))) (ask 17 (ask 122 (ask 20 part4_968 part4_2779) (ask 3 part4_1250 part4_2780)) (ask 31 (ask 101 part4_2781 part4_2782) (ask 38 part4_2783 part4_2785))))

def part4_2787 : Tree :=
  (ask 19 (ask 40 (ask 12 (ask 26 part4_6 (leaf 5)) (leaf 5)) (ask 34 (leaf 5) (leaf 3))) (leaf 3))

def part4_2788 : Tree :=
  (ask 20 (ask 35 (leaf 3) (ask 9 (leaf 5) (leaf 3))) (ask 9 (leaf 5) (ask 24 (leaf 5) (leaf 3))))

def part4_2789 : Tree :=
  (ask 34 (leaf 5) (ask 49 (leaf 5) (leaf 3)))

def part4_2790 : Tree :=
  (ask 9 (ask 19 (leaf 5) (leaf 3)) (leaf 3))

def part4_2791 : Tree :=
  (ask 24 (leaf 5) (ask 84 (leaf 5) (ask 2 (leaf 3) (leaf 2))))

def part4_2792 : Tree :=
  (ask 39 (leaf 5) (ask 54 (leaf 5) (leaf 3)))

def part4_2793 : Tree :=
  (ask 39 (leaf 5) (ask 69 (leaf 5) (ask 11 (leaf 3) (leaf 2))))

def part4_2794 : Tree :=
  (ask 110 (leaf 3) (ask 26 (ask 1 (leaf 5) (leaf 3)) (ask 12 (leaf 5) (ask 33 (leaf 5) part4_1913))))

def part4_2795 : Tree :=
  (ask 5 (ask 54 (ask 110 (ask 75 part4_2787 part4_2788) (ask 19 (leaf 5) part4_2789)) (ask 20 (ask 35 (leaf 3) part4_2790) (ask 50 part4_2790 part4_2791))) (ask 19 (ask 9 (leaf 5) (ask 24 (leaf 5) part4_2792)) (ask 124 (ask 9 (leaf 5) part4_2793) (ask 54 part4_2789 part4_2794))))

def part4_2796 : Tree :=
  (ask 29 (leaf 5) (leaf 2))

def part4_2797 : Tree :=
  (ask 49 (leaf 5) (ask 3 (leaf 3) (leaf 2)))

def part4_2798 : Tree :=
  (ask 5 (ask 11 (leaf 3) (leaf 2)) (leaf 2))

def part4_2799 : Tree :=
  (ask 19 (leaf 5) (leaf 7))

def part4_2800 : Tree :=
  (ask 18 (ask 3 (leaf 5) (leaf 2)) (ask 11 (leaf 5) (ask 32 (leaf 5) (ask 5 (leaf 7) part4_2799))))

def part4_2801 : Tree :=
  (ask 11 (ask 1 (leaf 5) (leaf 3)) (ask 18 (leaf 5) (ask 39 (leaf 5) (ask 102 (leaf 5) (leaf 7)))))

def part4_2802 : Tree :=
  (ask 53 (ask 3 (leaf 5) (leaf 3)) (ask 39 (leaf 5) (ask 46 (leaf 5) (leaf 7))))

def part4_2803 : Tree :=
  (ask 18 (leaf 5) (ask 109 (ask 9 (leaf 5) (leaf 3)) (ask 53 (leaf 5) (leaf 7))))

def part4_2804 : Tree :=
  (ask 137 (leaf 5) (leaf 7))

def part4_2805 : Tree :=
  (ask 109 (ask 5 (leaf 7) (ask 19 (leaf 5) (leaf 7))) (leaf 7))

def part4_2806 : Tree :=
  (ask 39 (ask 109 (leaf 5) (ask 5 (leaf 7) (ask 19 (leaf 5) (leaf 7)))) (ask 18 (ask 53 (leaf 5) (leaf 7)) (ask 46 (ask 81 (leaf 5) (leaf 7)) (ask 102 part4_2804 part4_2805))))

def part4_2807 : Tree :=
  (ask 144 (ask 109 (ask 9 (leaf 5) (ask 19 (leaf 5) part4_2796)) (ask 39 (ask 19 (leaf 5) part4_2797) (ask 200 part4_2798 part4_2800))) (ask 32 (ask 172 (ask 27 (leaf 5) part4_1415) (ask 95 (leaf 3) part4_2801)) (ask 11 (ask 81 (leaf 5) part4_2802) (ask 88 part4_2803 part4_2806))))

def part4_2808 : Tree :=
  (ask 76 (leaf 5) (ask 2 (leaf 3) (leaf 2)))

def part4_2809 : Tree :=
  (ask 32 (ask 12 (leaf 5) (leaf 3)) (ask 18 (leaf 5) (ask 39 (leaf 5) (ask 151 (leaf 5) (leaf 7)))))

def part4_2810 : Tree :=
  (ask 44 (leaf 5) (ask 6 (leaf 3) (leaf 2)))

def part4_2811 : Tree :=
  (ask 53 (ask 8 (leaf 5) (leaf 2)) (ask 32 (leaf 5) (ask 46 (leaf 5) (ask 109 (leaf 5) (leaf 7)))))

def part4_2812 : Tree :=
  (ask 137 (ask 12 (leaf 5) (ask 2 (leaf 3) (leaf 2))) (ask 46 (leaf 5) (ask 88 (leaf 5) (leaf 7))))

def part4_2813 : Tree :=
  (ask 81 (leaf 5) (ask 151 (ask 6 (leaf 5) (leaf 3)) (ask 32 (leaf 5) (leaf 7))))

def part4_2814 : Tree :=
  (ask 109 (ask 144 (leaf 5) (leaf 7)) (leaf 7))

def part4_2815 : Tree :=
  (ask 32 (ask 102 (leaf 5) (ask 137 (leaf 5) (leaf 7))) (ask 18 (ask 88 (leaf 5) (leaf 7)) (ask 81 (ask 151 (leaf 5) (leaf 7)) (ask 102 part4_2804 part4_2814))))

def part4_2816 : Tree :=
  (ask 116 (ask 46 (ask 6 (leaf 5) (ask 21 (leaf 5) part4_209)) (ask 81 (ask 16 (leaf 5) part4_2808) (ask 95 (leaf 3) part4_2809))) (ask 39 (ask 144 (ask 14 (leaf 5) part4_2810) (ask 95 (leaf 2) part4_2811)) (ask 53 (ask 18 (leaf 5) part4_2812) (ask 46 part4_2813 part4_2815))))

def part4_2817 : Tree :=
  (ask 3 (leaf 5) (ask 13 (leaf 5) (leaf 2)))

def part4_2818 : Tree :=
  (ask 39 (ask 14 (leaf 5) (leaf 3)) (ask 172 (ask 2 (leaf 5) (leaf 3)) (ask 123 (leaf 5) (leaf 7))))

def part4_2819 : Tree :=
  (ask 60 (leaf 3) (ask 102 (ask 22 (leaf 5) (leaf 3)) (ask 53 (leaf 5) (ask 144 (leaf 5) (leaf 7)))))

def part4_2820 : Tree :=
  (ask 32 (leaf 5) (ask 123 (ask 8 (leaf 5) (leaf 3)) (ask 137 (leaf 5) (leaf 7))))

def part4_2821 : Tree :=
  (ask 144 (leaf 5) (leaf 7))

def part4_2822 : Tree :=
  (ask 53 (ask 123 (leaf 5) (ask 158 (leaf 5) (leaf 7))) (ask 32 (ask 137 (leaf 5) (leaf 7)) (ask 46 (ask 81 (leaf 5) (leaf 7)) (ask 109 part4_2821 part4_1862))))

def part4_2823 : Tree :=
  (ask 39 (leaf 5) (ask 172 (ask 2 (leaf 5) (leaf 3)) (ask 5 (leaf 7) (ask 19 (leaf 5) (leaf 7)))))

def part4_2824 : Tree :=
  (ask 88 (leaf 3) (leaf 7))

def part4_2825 : Tree :=
  (ask 102 (ask 2 (leaf 5) (ask 17 (leaf 5) (leaf 3))) (ask 46 (leaf 3) (ask 39 (leaf 5) (ask 207 (leaf 5) part4_2824))))

def part4_2826 : Tree :=
  (ask 179 (ask 5 (leaf 7) (ask 19 (leaf 5) (leaf 7))) (leaf 7))

def part4_2827 : Tree :=
  (ask 39 (ask 179 (ask 14 (leaf 5) (ask 24 (leaf 5) (leaf 2))) (ask 5 (leaf 7) (ask 19 (leaf 5) (leaf 7)))) (ask 46 (ask 151 (ask 6 (leaf 5) (leaf 3)) (leaf 7)) (ask 32 (ask 102 (leaf 5) (leaf 7)) (ask 53 part4_1343 part4_2826))))

def part4_2828 : Tree :=
  (ask 137 (leaf 5) (ask 172 (leaf 5) (ask 207 (leaf 5) (leaf 7))))

def part4_2829 : Tree :=
  (ask 81 (leaf 5) (leaf 7))

def part4_2830 : Tree :=
  (ask 137 (ask 172 (leaf 5) (leaf 7)) (leaf 7))

def part4_2831 : Tree :=
  (ask 207 (ask 137 (leaf 5) (ask 172 (leaf 5) (leaf 7))) (ask 53 (ask 158 (ask 3 (leaf 5) (leaf 3)) (leaf 7)) (ask 39 (ask 144 (leaf 5) (leaf 7)) (ask 46 part4_2829 part4_2830))))

def part4_2832 : Tree :=
  (ask 53 (ask 88 (leaf 5) (leaf 7)) (ask 102 (ask 137 (leaf 5) (leaf 7)) (leaf 7)))

def part4_2833 : Tree :=
  (ask 50 (ask 46 (ask 15 (leaf 7) (ask 85 (leaf 7) (leaf 5))) (leaf 7)) (ask 116 (ask 46 (leaf 5) (ask 81 (leaf 5) (leaf 7))) (ask 46 (ask 151 part4_1068 (leaf 7)) (ask 39 part4_2821 part4_2832))))

def part4_2834 : Tree :=
  (ask 102 (ask 172 (leaf 5) (leaf 7)) (leaf 7))

def part4_2835 : Tree :=
  (ask 123 (leaf 5) (leaf 7))

def part4_2836 : Tree :=
  (ask 39 (leaf 5) (leaf 7))

def part4_2837 : Tree :=
  (ask 88 (ask 123 (leaf 5) (leaf 7)) (leaf 7))

def part4_2838 : Tree :=
  (ask 179 (leaf 5) (ask 29 (leaf 5) (leaf 7)))

def part4_2839 : Tree :=
  (ask 179 (ask 29 (leaf 5) (leaf 7)) (leaf 7))

def part4_2840 : Tree :=
  (ask 116 (leaf 5) (leaf 7))

def part4_2841 : Tree :=
  (ask 12 (ask 102 (ask 137 (leaf 5) (leaf 7)) (leaf 7)) (ask 19 (ask 144 (ask 179 (leaf 5) (leaf 7)) (leaf 7)) (ask 46 (ask 81 part4_2840 (leaf 7)) (ask 53 part4_2837 (leaf 7)))))

def part4_2842 : Tree :=
  (ask 57 (ask 137 (ask 102 (leaf 5) (ask 172 (leaf 5) (leaf 7))) (ask 39 (ask 144 part4_1488 (leaf 7)) (ask 53 part4_1343 part4_2834))) (ask 8 (ask 53 (ask 88 (leaf 5) part4_2835) (ask 29 part4_2836 part4_2837)) (ask 39 (ask 144 part4_2838 part4_2839) (ask 5 (leaf 7) part4_2841))))

def part4_2843 : Tree :=
  (ask 18 (ask 88 (ask 53 (leaf 5) (ask 158 part4_2817 part4_2818)) (ask 39 (ask 109 part4_2077 part4_2819) (ask 102 part4_2820 part4_2822))) (ask 109 (ask 144 (ask 179 (leaf 5) part4_2823) (ask 172 part4_2825 part4_2827)) (ask 32 (ask 102 part4_2828 part4_2831) (ask 1 part4_2833 part4_2842))))

def part4_2844 : Tree :=
  (ask 25 (ask 95 (ask 10 (ask 39 part4_2673 part4_2682) (ask 102 part4_2695 part4_2706)) (ask 10 (ask 24 part4_2717 part4_2724) (ask 52 part4_2734 part4_2747))) (ask 67 (ask 24 (ask 115 part4_2757 part4_2762) (ask 52 part4_2773 part4_2786)) (ask 74 (ask 179 part4_2795 part4_2807) (ask 11 part4_2816 part4_2843))))

def part4_2845 : Tree :=
  (ask 5 (ask 19 (ask 26 (ask 33 (leaf 7) part4_37) (ask 61 (leaf 7) part4_10)) (ask 64 (leaf 7) (ask 54 (leaf 7) (leaf 5)))) (ask 50 (leaf 7) (ask 85 (leaf 7) (leaf 5))))

def part4_2846 : Tree :=
  (ask 135 (leaf 7) (ask 170 (leaf 7) (leaf 5)))

def part4_2847 : Tree :=
  (ask 24 (leaf 5) (leaf 3))

def part4_2848 : Tree :=
  (ask 15 (ask 8 (ask 29 (ask 12 part4_2845 (leaf 7)) (ask 64 part4_1012 part4_253)) (ask 23 (ask 29 part4_41 part4_594) (ask 43 part4_203 (leaf 5)))) (ask 100 (ask 93 (ask 44 part4_2846 part4_54) (ask 198 (leaf 7) part4_2847)) (ask 135 (ask 170 (leaf 7) (leaf 5)) (leaf 5))))

def part4_2849 : Tree :=
  (ask 86 (ask 100 (leaf 7) (ask 135 (leaf 7) (leaf 5))) (ask 121 (leaf 7) (leaf 5)))

def part4_2850 : Tree :=
  (ask 57 (ask 51 (ask 58 (ask 44 part4_2849 part4_54) (ask 163 (leaf 7) part4_401)) (ask 86 (ask 121 (leaf 7) (leaf 5)) (leaf 5))) (ask 51 (leaf 7) (ask 86 (leaf 7) (ask 121 (leaf 7) (leaf 5)))))

def part4_2851 : Tree :=
  (ask 170 (leaf 7) (ask 205 (leaf 7) (leaf 5)))

def part4_2852 : Tree :=
  (ask 135 (ask 23 (ask 44 (ask 51 part4_2851 part4_152) (ask 114 (leaf 7) (leaf 5))) (ask 44 (ask 58 (leaf 7) (leaf 5)) (leaf 3))) (ask 170 (ask 205 (leaf 7) (leaf 5)) (leaf 5)))

def part4_2853 : Tree :=
  (ask 135 (ask 170 (ask 205 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5))

def part4_2854 : Tree :=
  (ask 205 (ask 44 (ask 51 (ask 58 part4_49 part4_107) (ask 86 (leaf 7) (leaf 5))) (ask 86 (ask 114 (leaf 7) (leaf 5)) (ask 6 (leaf 3) (leaf 2)))) (ask 65 (ask 100 (leaf 7) (leaf 5)) (leaf 5)))

def part4_2855 : Tree :=
  (ask 58 (ask 44 (ask 65 (ask 163 (leaf 7) (leaf 5)) (ask 11 (leaf 5) (leaf 3))) (leaf 3)) (ask 17 (leaf 5) (ask 11 (leaf 5) (leaf 3))))

def part4_2856 : Tree :=
  (ask 58 (ask 23 (ask 65 (leaf 7) (leaf 5)) (ask 11 (leaf 5) (leaf 3))) (leaf 5))

def part4_2857 : Tree :=
  (ask 65 (ask 23 (ask 44 (ask 51 part4_130 part4_152) (ask 184 (leaf 7) (leaf 5))) (ask 58 (leaf 7) (leaf 5))) (ask 100 (ask 135 (leaf 7) (leaf 5)) (leaf 5)))

def part4_2858 : Tree :=
  (ask 44 (ask 135 (ask 184 (leaf 7) (leaf 5)) (ask 3 (leaf 5) (leaf 3))) (leaf 5))

def part4_2859 : Tree :=
  (ask 51 (ask 114 (ask 58 (ask 65 (leaf 7) (leaf 5)) (leaf 5)) (ask 6 (leaf 5) (leaf 3))) (leaf 3))

def part4_2860 : Tree :=
  (ask 12 (leaf 5) (ask 6 (leaf 5) (leaf 3)))

def part4_2861 : Tree :=
  (ask 93 (ask 65 (ask 114 (leaf 7) (leaf 5)) (leaf 5)) (ask 21 (leaf 5) (ask 5 (leaf 3) (leaf 2))))

def part4_2862 : Tree :=
  (ask 17 (leaf 5) (ask 11 (leaf 5) (leaf 3)))

def part4_2863 : Tree :=
  (ask 9 (ask 128 (ask 65 (ask 1 part4_2848 part4_2850) (ask 100 part4_2852 part4_2853)) (ask 93 (ask 23 part4_2854 part4_2855) (ask 198 part4_2856 (leaf 5)))) (ask 149 (ask 93 (ask 114 part4_2857 part4_2858) (ask 23 part4_2859 part4_2860)) (ask 184 (ask 44 part4_2861 part4_2862) (leaf 5))))

def part4_2864 : Tree :=
  (ask 121 (leaf 7) (ask 156 (leaf 7) (leaf 5)))

def part4_2865 : Tree :=
  (ask 51 (ask 23 (ask 44 (ask 65 part4_2864 part4_600) (ask 114 (leaf 7) (leaf 5))) (ask 93 (leaf 7) (leaf 5))) (ask 121 (ask 156 (leaf 7) (leaf 5)) (leaf 5)))

def part4_2866 : Tree :=
  (ask 65 (ask 121 (ask 135 (leaf 7) (leaf 5)) (ask 13 (leaf 5) (leaf 3))) (leaf 5))

def part4_2867 : Tree :=
  (ask 51 (ask 44 (ask 65 (leaf 7) (leaf 5)) (leaf 5)) (ask 3 (leaf 5) (leaf 3)))

def part4_2868 : Tree :=
  (ask 100 (ask 9 (ask 23 (ask 51 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5)) (ask 22 (leaf 5) (leaf 3)))

def part4_2869 : Tree :=
  (ask 52 (leaf 5) (ask 8 (leaf 3) (leaf 2)))

def part4_2870 : Tree :=
  (ask 58 (ask 65 (ask 121 (leaf 7) (leaf 5)) (leaf 5)) (ask 19 (leaf 5) (leaf 3)))

def part4_2871 : Tree :=
  (ask 32 (leaf 5) (ask 6 (leaf 3) (leaf 2)))

def part4_2872 : Tree :=
  (ask 32 (leaf 5) (leaf 2))

def part4_2873 : Tree :=
  (ask 86 (ask 58 (ask 9 (ask 100 part4_2865 part4_2866) (ask 184 part4_2867 (leaf 5))) (ask 198 (ask 37 part4_2868 (leaf 3)) (ask 22 (leaf 5) part4_2869))) (ask 51 (ask 156 (ask 44 part4_2870 part4_2871) (ask 12 part4_2774 part4_2775)) (ask 12 (leaf 5) (ask 22 (leaf 5) part4_2872))))

def part4_2874 : Tree :=
  (ask 114 (leaf 7) (ask 149 (leaf 7) (leaf 5)))

def part4_2875 : Tree :=
  (ask 44 (ask 16 (ask 58 (ask 65 part4_2874 part4_600) (ask 93 (leaf 7) (leaf 5))) (ask 51 (leaf 7) (leaf 5))) (ask 114 (ask 149 (leaf 7) (leaf 5)) (leaf 5)))

def part4_2876 : Tree :=
  (ask 65 (ask 205 (ask 44 (leaf 7) (leaf 5)) (ask 1 (leaf 5) (leaf 3))) (leaf 5))

def part4_2877 : Tree :=
  (ask 44 (ask 65 (ask 93 (leaf 7) (leaf 5)) (leaf 5)) (ask 11 (leaf 5) (leaf 3)))

def part4_2878 : Tree :=
  (ask 16 (ask 23 (ask 44 (ask 65 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5)) (ask 22 (leaf 5) (leaf 3)))

def part4_2879 : Tree :=
  (ask 67 (leaf 5) (ask 3 (leaf 3) (leaf 2)))

def part4_2880 : Tree :=
  (ask 58 (ask 65 (ask 114 (leaf 7) (leaf 5)) (leaf 5)) (ask 1 (leaf 5) (leaf 3)))

def part4_2881 : Tree :=
  (ask 27 (leaf 5) (ask 5 (leaf 3) (leaf 2)))

def part4_2882 : Tree :=
  (ask 27 (leaf 5) (ask 37 (leaf 5) (leaf 2)))

def part4_2883 : Tree :=
  (ask 27 (ask 37 (leaf 5) (leaf 2)) (leaf 2))

def part4_2884 : Tree :=
  (ask 37 (leaf 5) (leaf 2))

def part4_2885 : Tree :=
  (ask 9 (ask 121 (ask 23 (ask 100 part4_2875 part4_2876) (ask 58 part4_2877 (leaf 5))) (ask 191 (ask 37 part4_2878 (leaf 3)) (ask 37 (leaf 5) part4_2879))) (ask 44 (ask 149 (ask 51 part4_2880 part4_2881) (ask 17 part4_2882 part4_2883)) (ask 17 (leaf 5) (ask 27 (leaf 5) part4_2884))))

def part4_2886 : Tree :=
  (ask 127 (ask 1 (ask 8 (ask 15 part4_682 (leaf 5)) (leaf 5)) (ask 37 (leaf 5) (leaf 3))) (leaf 3))

def part4_2887 : Tree :=
  (ask 37 (leaf 5) (ask 52 (leaf 5) (leaf 3)))

def part4_2888 : Tree :=
  (ask 67 (leaf 5) (ask 97 (leaf 5) (ask 3 (leaf 3) (leaf 2))))

def part4_2889 : Tree :=
  (ask 67 (leaf 5) (ask 82 (leaf 5) (leaf 3)))

def part4_2890 : Tree :=
  (ask 52 (ask 67 (leaf 5) (leaf 3)) (leaf 3))

def part4_2891 : Tree :=
  (ask 52 (leaf 5) (ask 82 (leaf 5) (ask 6 (leaf 3) (leaf 2))))

def part4_2892 : Tree :=
  (ask 67 (ask 82 (leaf 5) (leaf 3)) (leaf 3))

def part4_2893 : Tree :=
  (ask 52 (leaf 5) (ask 67 (leaf 5) (leaf 3)))

def part4_2894 : Tree :=
  (ask 37 (ask 52 (leaf 5) (ask 67 (leaf 5) (leaf 3))) (ask 52 (ask 67 (leaf 5) (leaf 3)) (leaf 3)))

def part4_2895 : Tree :=
  (ask 57 (leaf 5) (leaf 7))

def part4_2896 : Tree :=
  (ask 99 (leaf 3) (ask 15 (ask 10 (leaf 5) (leaf 3)) (ask 1 (leaf 5) (ask 8 (leaf 5) part4_2895))))

def part4_2897 : Tree :=
  (ask 22 (ask 134 (ask 29 (ask 99 part4_2886 part4_2887) (ask 37 (leaf 5) part4_2888)) (ask 37 (leaf 5) (ask 52 (leaf 5) part4_2889))) (ask 29 (ask 37 (ask 14 part4_2890 part4_2891) (ask 52 part4_2892 (leaf 3))) (ask 127 (ask 37 (leaf 5) part4_2893) (ask 92 part4_2894 part4_2896))))

def part4_2898 : Tree :=
  (ask 120 (leaf 7) (ask 155 (leaf 7) (leaf 5)))

def part4_2899 : Tree :=
  (ask 85 (ask 78 (ask 1 (ask 99 part4_2898 part4_58) (ask 71 (leaf 7) (leaf 5))) (ask 183 (leaf 7) (ask 6 (leaf 5) (leaf 3)))) (ask 120 (ask 155 (leaf 7) (leaf 5)) (leaf 5)))

def part4_2900 : Tree :=
  (ask 78 (ask 85 (ask 8 (leaf 7) (leaf 5)) (ask 1 (leaf 5) (leaf 3))) (leaf 5))

def part4_2901 : Tree :=
  (ask 1 (ask 43 (ask 85 (ask 99 (leaf 7) (leaf 5)) (leaf 5)) (ask 16 (leaf 5) (leaf 3))) (leaf 3))

def part4_2902 : Tree :=
  (ask 22 (leaf 5) (ask 16 (leaf 5) (ask 8 (leaf 3) (leaf 2))))

def part4_2903 : Tree :=
  (ask 78 (ask 1 (ask 85 (leaf 7) (leaf 5)) (ask 13 (leaf 5) (leaf 3))) (ask 24 (leaf 5) (ask 8 (leaf 3) (leaf 2))))

def part4_2904 : Tree :=
  (ask 12 (leaf 5) (ask 42 (leaf 5) (ask 8 (leaf 3) (leaf 2))))

def part4_2905 : Tree :=
  (ask 36 (ask 8 (ask 64 (ask 120 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5)) (ask 12 (leaf 5) (ask 8 (leaf 3) (leaf 2))))

def part4_2906 : Tree :=
  (ask 12 (ask 22 (leaf 5) (ask 32 (leaf 5) (leaf 2))) (ask 22 (ask 32 (leaf 5) (leaf 2)) (leaf 2)))

def part4_2907 : Tree :=
  (ask 52 (leaf 5) (ask 82 (leaf 5) (ask 8 (leaf 3) (leaf 2))))

def part4_2908 : Tree :=
  (ask 32 (leaf 5) (ask 42 (leaf 5) (leaf 2)))

def part4_2909 : Tree :=
  (ask 32 (ask 42 (leaf 5) (leaf 2)) (leaf 2))

def part4_2910 : Tree :=
  (ask 50 (ask 36 (ask 64 (ask 43 part4_2899 part4_2900) (ask 204 part4_2901 part4_2902)) (ask 176 (ask 99 part4_2903 part4_968) (ask 32 part4_2904 part4_1403))) (ask 92 (ask 85 (ask 190 part4_2905 part4_2906) (ask 22 (leaf 5) part4_2907)) (ask 12 (ask 22 part4_2908 part4_2909) (ask 22 part4_2909 (leaf 2)))))

def part4_2911 : Tree :=
  (ask 20 (ask 35 (leaf 3) (ask 22 (leaf 5) (leaf 3))) (ask 22 (leaf 5) (ask 37 (leaf 5) (leaf 3))))

def part4_2912 : Tree :=
  (ask 72 (leaf 5) (ask 132 (leaf 5) (ask 8 (leaf 3) (leaf 2))))

def part4_2913 : Tree :=
  (ask 42 (leaf 5) (ask 72 (leaf 5) (ask 8 (leaf 3) (leaf 2))))

def part4_2914 : Tree :=
  (ask 22 (leaf 5) (ask 32 (leaf 5) (ask 52 (leaf 5) (leaf 2))))

def part4_2915 : Tree :=
  (ask 32 (ask 72 (leaf 5) (ask 132 (leaf 5) (ask 8 (leaf 3) (leaf 2)))) (ask 22 (ask 52 (leaf 5) (leaf 2)) (leaf 2)))

def part4_2916 : Tree :=
  (ask 26 (ask 6 (ask 21 (leaf 5) (leaf 3)) (leaf 3)) (ask 47 (ask 42 (leaf 5) (ask 8 (leaf 3) (leaf 2))) (ask 19 (leaf 5) (ask 33 (leaf 5) (leaf 7)))))

def part4_2917 : Tree :=
  (ask 12 (ask 5 (ask 110 (ask 40 part4_2763 part4_2911) (ask 42 (leaf 5) part4_2912)) (ask 27 (leaf 5) (ask 42 (leaf 5) part4_2766))) (ask 110 (ask 20 (ask 27 part4_2599 (leaf 3)) (ask 50 part4_2767 part4_2913)) (ask 117 (ask 42 part4_2914 part4_2915) (ask 82 part4_2771 part4_2916))))

def part4_2918 : Tree :=
  (ask 33 (ask 26 (ask 40 (ask 54 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5)) (ask 12 (leaf 5) (leaf 3)))

def part4_2919 : Tree :=
  (ask 22 (leaf 5) (ask 37 (leaf 5) (leaf 3)))

def part4_2920 : Tree :=
  (ask 27 (leaf 5) (ask 37 (leaf 5) (ask 57 (leaf 5) (leaf 2))))

def part4_2921 : Tree :=
  (ask 17 (leaf 5) (ask 32 (leaf 5) (ask 62 (leaf 5) (leaf 3))))

def part4_2922 : Tree :=
  (ask 117 (leaf 5) (ask 61 (ask 11 (leaf 5) (leaf 3)) (ask 33 (leaf 5) (ask 82 (leaf 5) (leaf 7)))))

def part4_2923 : Tree :=
  (ask 5 (ask 89 (ask 110 (ask 19 part4_2918 part4_2919) (ask 12 (leaf 5) part4_2774)) (leaf 5)) (ask 47 (leaf 5) (ask 152 (ask 17 (leaf 5) part4_2920) (ask 12 part4_2921 part4_2922))))

def part4_2924 : Tree :=
  (ask 72 (leaf 5) (ask 132 (leaf 5) (ask 10 (leaf 3) (leaf 2))))

def part4_2925 : Tree :=
  (ask 12 (ask 32 (leaf 5) (ask 42 (leaf 5) (leaf 2))) (ask 32 (ask 42 (leaf 5) (leaf 2)) (leaf 2)))

def part4_2926 : Tree :=
  (ask 1 (ask 6 (leaf 5) (leaf 2)) (ask 8 (leaf 5) (ask 197 (leaf 5) (leaf 7))))

def part4_2927 : Tree :=
  (ask 27 (leaf 5) (ask 42 (leaf 5) (ask 72 (leaf 5) (leaf 3))))

def part4_2928 : Tree :=
  (ask 27 (ask 42 (leaf 5) (ask 72 (leaf 5) (leaf 3))) (ask 42 (ask 72 (leaf 5) (leaf 3)) (leaf 3)))

def part4_2929 : Tree :=
  (ask 12 (leaf 5) (ask 27 (leaf 5) (leaf 3)))

def part4_2930 : Tree :=
  (ask 64 (leaf 3) (ask 1 (ask 6 (leaf 5) (leaf 3)) (ask 8 (leaf 5) (ask 127 (leaf 5) (leaf 7)))))

def part4_2931 : Tree :=
  (ask 6 (leaf 5) (ask 36 (leaf 5) (ask 8 (leaf 3) (leaf 2))))

def part4_2932 : Tree :=
  (ask 50 (leaf 3) (ask 8 (ask 3 (leaf 5) (leaf 3)) (ask 36 (leaf 5) (ask 92 (leaf 5) (leaf 7)))))

def part4_2933 : Tree :=
  (ask 78 (leaf 5) (ask 92 (ask 12 (leaf 5) (leaf 3)) (ask 43 (leaf 5) (leaf 7))))

def part4_2934 : Tree :=
  (ask 197 (leaf 5) (leaf 7))

def part4_2935 : Tree :=
  (ask 92 (ask 127 (leaf 5) (ask 197 (leaf 5) (leaf 7))) (ask 1 (ask 106 (ask 6 (leaf 5) (leaf 3)) (leaf 7)) (ask 43 (ask 78 (leaf 5) (leaf 7)) (ask 127 part4_2934 (leaf 7)))))

def part4_2936 : Tree :=
  (ask 57 (ask 22 (ask 12 (leaf 5) (ask 42 (leaf 5) part4_2924)) (ask 92 (ask 12 (leaf 5) part4_2913) (ask 127 part4_2925 part4_2926))) (ask 22 (ask 92 (ask 12 part4_2927 part4_2928) (ask 197 part4_2929 part4_2930)) (ask 71 (ask 1 part4_2931 part4_2932) (ask 8 part4_2933 part4_2935))))

def part4_2937 : Tree :=
  (ask 95 (leaf 7) (ask 130 (leaf 7) (leaf 5)))

def part4_2938 : Tree :=
  (ask 60 (ask 39 (ask 46 (ask 53 part4_2937 part4_452) (ask 81 (leaf 7) (leaf 5))) (ask 144 (leaf 7) (leaf 5))) (ask 95 (ask 130 (leaf 7) (leaf 5)) (leaf 5)))

def part4_2939 : Tree :=
  (ask 39 (ask 130 (ask 144 (leaf 7) (leaf 5)) (ask 1 (leaf 5) (leaf 3))) (leaf 5))

def part4_2940 : Tree :=
  (ask 95 (ask 39 (ask 81 (leaf 7) (leaf 5)) (leaf 5)) (ask 8 (leaf 5) (leaf 3)))

def part4_2941 : Tree :=
  (ask 11 (ask 53 (ask 60 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5))

def part4_2942 : Tree :=
  (ask 46 (ask 18 (ask 39 (ask 130 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5)) (ask 22 (leaf 5) (leaf 3)))

def part4_2943 : Tree :=
  (ask 52 (leaf 5) (leaf 3))

def part4_2944 : Tree :=
  (ask 25 (ask 18 (ask 11 (ask 109 part4_2938 part4_2939) (ask 46 part4_2940 (leaf 5))) (ask 88 (ask 39 part4_2941 part4_2431) (ask 12 (leaf 5) part4_1326))) (ask 60 (ask 95 (ask 67 part4_2942 (leaf 3)) (ask 37 (leaf 5) part4_2879)) (ask 22 (leaf 5) (ask 37 (leaf 5) part4_2943))))

def part4_2945 : Tree :=
  (ask 8 (ask 1 (ask 50 (leaf 7) (leaf 5)) (ask 13 (leaf 5) (leaf 3))) (ask 14 (leaf 5) (ask 6 (leaf 3) (leaf 2))))

def part4_2946 : Tree :=
  (ask 17 (ask 47 (leaf 5) (leaf 3)) (leaf 3))

def part4_2947 : Tree :=
  (ask 62 (leaf 5) (ask 92 (leaf 5) (ask 6 (leaf 3) (leaf 2))))

def part4_2948 : Tree :=
  (ask 22 (ask 42 (leaf 5) (leaf 2)) (leaf 2))

def part4_2949 : Tree :=
  (ask 122 (leaf 5) (ask 6 (leaf 3) (leaf 2)))

def part4_2950 : Tree :=
  (ask 22 (leaf 5) (ask 42 (leaf 5) (leaf 2)))

def part4_2951 : Tree :=
  (ask 17 (leaf 5) (ask 47 (leaf 5) (leaf 3)))

def part4_2952 : Tree :=
  (ask 36 (ask 11 (leaf 5) (leaf 3)) (ask 8 (leaf 5) (ask 57 (leaf 5) (leaf 7))))

def part4_2953 : Tree :=
  (ask 15 (ask 99 (ask 204 (ask 29 part4_2945 part4_2946) (ask 12 part4_2947 part4_2948)) (ask 62 (leaf 5) (ask 92 (leaf 5) part4_2949))) (ask 92 (leaf 5) (ask 197 (ask 12 (leaf 5) part4_2950) (ask 22 part4_2951 part4_2952))))

def part4_2954 : Tree :=
  (ask 26 (ask 19 (ask 33 (leaf 7) (leaf 5)) (ask 1 (leaf 5) (leaf 3))) (ask 20 (leaf 5) (ask 6 (leaf 3) (leaf 2))))

def part4_2955 : Tree :=
  (ask 22 (ask 52 (leaf 5) (leaf 2)) (leaf 2))

def part4_2956 : Tree :=
  (ask 52 (leaf 5) (leaf 2))

def part4_2957 : Tree :=
  (ask 92 (leaf 5) (ask 10 (leaf 3) (leaf 2)))

def part4_2958 : Tree :=
  (ask 33 (ask 8 (leaf 5) (ask 6 (leaf 3) (leaf 2))) (ask 26 (leaf 5) (ask 47 (leaf 5) (leaf 7))))

def part4_2959 : Tree :=
  (ask 12 (ask 75 (ask 54 (ask 5 part4_2954 part4_2946) (ask 42 part4_2947 part4_2955)) (ask 62 (leaf 5) (ask 92 (leaf 5) part4_2949))) (ask 5 (ask 22 (ask 42 part4_2956 (leaf 2)) (leaf 2)) (ask 82 (ask 62 (leaf 5) part4_2957) (ask 89 (leaf 2) part4_2958))))

def part4_2960 : Tree :=
  (ask 62 (leaf 5) (ask 10 (leaf 3) (leaf 2)))

def part4_2961 : Tree :=
  (ask 18 (ask 8 (leaf 5) (leaf 3)) (ask 11 (leaf 5) (ask 74 (leaf 5) (leaf 7))))

def part4_2962 : Tree :=
  (ask 47 (ask 62 (leaf 5) (leaf 3)) (leaf 3))

def part4_2963 : Tree :=
  (ask 46 (ask 11 (leaf 5) (leaf 3)) (ask 18 (leaf 5) (ask 172 (leaf 5) (leaf 7))))

def part4_2964 : Tree :=
  (ask 144 (leaf 3) (ask 81 (ask 11 (leaf 5) (leaf 3)) (ask 53 (leaf 5) (leaf 7))))

def part4_2965 : Tree :=
  (ask 46 (leaf 5) (ask 81 (leaf 5) (leaf 7)))

def part4_2966 : Tree :=
  (ask 207 (leaf 5) (leaf 7))

def part4_2967 : Tree :=
  (ask 25 (ask 130 (ask 5 (leaf 5) (leaf 3)) (leaf 7)) (ask 81 (ask 186 (ask 26 (leaf 5) (leaf 3)) (leaf 7)) (ask 53 (ask 88 (leaf 5) (leaf 7)) (ask 172 part4_2966 (leaf 7)))))

def part4_2968 : Tree :=
  (ask 39 (ask 60 (ask 6 (leaf 3) (ask 12 (leaf 3) part4_1309)) (ask 165 (ask 6 part4_1322 part4_1206) (ask 67 part4_2960 part4_2961))) (ask 67 (ask 207 (ask 17 part4_2947 part4_2962) (ask 109 (leaf 3) part4_2963)) (ask 18 (ask 88 part4_1841 part4_2964) (ask 11 part4_2965 part4_2967))))

def part4_2969 : Tree :=
  (ask 24 (ask 101 (leaf 7) (ask 5 (leaf 5) (leaf 3))) (ask 12 (leaf 5) (ask 16 (leaf 3) (leaf 2))))

def part4_2970 : Tree :=
  (ask 30 (leaf 5) (ask 16 (leaf 3) (leaf 2)))

def part4_2971 : Tree :=
  (ask 22 (ask 28 (leaf 3) (leaf 2)) (leaf 2))

def part4_2972 : Tree :=
  (ask 8 (ask 14 (leaf 3) (leaf 2)) (leaf 2))

def part4_2973 : Tree :=
  (ask 3 (ask 8 (leaf 5) (leaf 2)) (ask 17 (leaf 5) (ask 24 (leaf 5) (ask 31 (leaf 5) (leaf 7)))))

def part4_2974 : Tree :=
  (ask 10 (ask 52 (ask 3 (ask 178 part4_2969 (leaf 2)) (ask 28 (leaf 3) part4_2628)) (ask 40 (ask 70 part4_2970 (leaf 2)) (leaf 2))) (ask 45 (leaf 2) (ask 115 (ask 16 part4_2971 (leaf 2)) (ask 185 part4_2972 part4_2973))))

def part4_2975 : Tree :=
  (ask 16 (leaf 3) (ask 28 (leaf 3) (leaf 2)))

def part4_2976 : Tree :=
  (ask 10 (leaf 3) (ask 32 (leaf 5) (ask 16 (leaf 3) (leaf 2))))

def part4_2977 : Tree :=
  (ask 64 (ask 8 (leaf 7) (ask 10 (leaf 3) (leaf 2))) (leaf 2))

def part4_2978 : Tree :=
  (ask 16 (ask 28 (leaf 3) (leaf 2)) (leaf 2))

def part4_2979 : Tree :=
  (ask 52 (leaf 3) (ask 26 (leaf 5) (ask 10 (leaf 3) (leaf 2))))

def part4_2980 : Tree :=
  (ask 197 (leaf 2) (ask 163 (ask 8 (leaf 5) (ask 10 (leaf 3) (leaf 2))) (ask 9 (leaf 5) (leaf 7))))

def part4_2981 : Tree :=
  (ask 12 (leaf 5) (ask 42 (leaf 5) (ask 10 (leaf 3) (leaf 2))))

def part4_2982 : Tree :=
  (ask 121 (ask 26 (leaf 5) (ask 10 (leaf 3) (leaf 2))) (ask 9 (leaf 5) (ask 23 (leaf 5) (ask 142 (leaf 5) (leaf 7)))))

def part4_2983 : Tree :=
  (ask 51 (ask 26 (leaf 5) (ask 6 (leaf 3) (leaf 2))) (ask 23 (leaf 5) (ask 114 (leaf 5) (leaf 7))))

def part4_2984 : Tree :=
  (ask 51 (leaf 5) (ask 58 (ask 3 (leaf 5) (leaf 3)) (ask 86 (leaf 5) (leaf 7))))

def part4_2985 : Tree :=
  (ask 107 (ask 142 (leaf 5) (leaf 7)) (leaf 7))

def part4_2986 : Tree :=
  (ask 23 (ask 58 (leaf 5) (ask 93 (leaf 5) (leaf 7))) (ask 44 (ask 114 (leaf 5) (leaf 7)) (ask 51 (ask 86 (leaf 5) (leaf 7)) (ask 58 part4_1410 part4_2985))))

def part4_2987 : Tree :=
  (ask 205 (ask 22 (ask 100 (ask 10 (leaf 3) part4_2975) (ask 142 part4_2976 part4_2977)) (ask 107 (ask 10 part4_2978 (leaf 2)) (ask 16 part4_2979 part4_2980))) (ask 37 (ask 107 (ask 22 part4_2981 part4_1196) (ask 100 (leaf 3) part4_2982)) (ask 9 (ask 44 (leaf 5) part4_2983) (ask 16 part4_2984 part4_2986))))

def part4_2988 : Tree :=
  (ask 78 (leaf 5) (ask 8 (leaf 3) (leaf 2)))

def part4_2989 : Tree :=
  (ask 18 (leaf 5) (ask 48 (leaf 5) (ask 14 (leaf 3) (leaf 2))))

def part4_2990 : Tree :=
  (ask 18 (ask 28 (leaf 5) (leaf 2)) (leaf 2))

def part4_2991 : Tree :=
  (ask 107 (ask 22 (leaf 5) (ask 8 (leaf 3) (leaf 2))) (ask 16 (leaf 5) (ask 93 (leaf 5) (leaf 7))))

def part4_2992 : Tree :=
  (ask 37 (ask 12 (leaf 5) (leaf 2)) (ask 16 (leaf 5) (ask 30 (leaf 5) (ask 58 (leaf 5) (leaf 7)))))

def part4_2993 : Tree :=
  (ask 32 (leaf 5) (ask 62 (leaf 5) (ask 10 (leaf 3) (leaf 2))))

def part4_2994 : Tree :=
  (ask 9 (leaf 2) (ask 51 (ask 6 (leaf 5) (leaf 2)) (ask 58 (leaf 5) (ask 107 (leaf 5) (leaf 7)))))

def part4_2995 : Tree :=
  (ask 16 (leaf 5) (ask 93 (ask 28 (leaf 5) (ask 6 (leaf 3) (leaf 2))) (ask 86 (leaf 5) (leaf 7))))

def part4_2996 : Tree :=
  (ask 142 (leaf 5) (leaf 7))

def part4_2997 : Tree :=
  (ask 58 (ask 93 (leaf 5) (ask 163 (leaf 5) (leaf 7))) (ask 16 (ask 86 (leaf 5) (leaf 7)) (ask 93 (ask 163 (leaf 5) (leaf 7)) (ask 107 part4_2996 (leaf 7)))))

def part4_2998 : Tree :=
  (ask 128 (ask 58 (ask 18 (leaf 5) (ask 48 (leaf 5) part4_2988)) (ask 163 (ask 8 part4_2989 part4_2990) (ask 44 (leaf 3) part4_2991))) (ask 65 (ask 9 (leaf 2) (ask 149 part4_2972 part4_2992)) (ask 37 (ask 142 part4_2993 part4_2994) (ask 51 part4_2995 part4_2997))))

def part4_2999 : Tree :=
  (ask 42 (leaf 5) (ask 132 (leaf 5) (ask 10 (leaf 3) (leaf 2))))

end TetraStereo.Combinatorics.Universal.Recover.Adaptive
