import TetraStereo.Combinatorics.LeapAdaptiveFourA

/-! # Subtrees for the four-error query strategy, part 2 -/
namespace TetraStereo.Combinatorics.Universal.Recover.Adaptive
open Tree

def part4_600 : Tree :=
  (ask 135 (leaf 7) (leaf 5))

def part4_601 : Tree :=
  (ask 98 (leaf 7) (ask 5 (leaf 5) (leaf 3)))

def part4_602 : Tree :=
  (ask 17 (leaf 5) (leaf 3))

def part4_603 : Tree :=
  (ask 23 (ask 65 (ask 9 (ask 19 part4_598 (leaf 7)) (ask 44 (leaf 7) part4_55)) (ask 100 (ask 170 (leaf 7) part4_599) (ask 30 part4_600 (leaf 5)))) (ask 65 (ask 58 (ask 128 (leaf 7) part4_601) (ask 93 part4_137 (leaf 5))) (ask 56 (ask 35 part4_478 part4_602) (leaf 3))))

def part4_604 : Tree :=
  (ask 5 (leaf 5) (leaf 3))

def part4_605 : Tree :=
  (ask 93 (ask 58 (ask 23 (ask 35 (leaf 7) part4_541) (ask 128 (leaf 7) part4_604)) (ask 23 (ask 128 (leaf 7) (leaf 5)) (leaf 5))) (ask 23 (ask 58 (ask 128 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5)))

def part4_606 : Tree :=
  (ask 8 (ask 15 (ask 22 (ask 29 (leaf 7) part4_26) (ask 57 (leaf 7) part4_29)) (ask 60 (leaf 7) (ask 50 (leaf 7) (leaf 5)))) (ask 53 (leaf 7) (ask 88 (leaf 7) (leaf 5))))

def part4_607 : Tree :=
  (ask 25 (ask 18 (ask 11 (ask 1 part4_606 (leaf 7)) (ask 81 (leaf 7) part4_430)) (ask 53 (ask 88 (leaf 7) part4_444) (ask 88 part4_444 (leaf 5)))) (ask 35 (ask 88 (ask 60 (leaf 7) part4_495) (ask 70 part4_478 (leaf 3))) (ask 60 (ask 95 (leaf 7) (leaf 5)) (leaf 5))))

def part4_608 : Tree :=
  (ask 91 (ask 70 (ask 56 (ask 98 (leaf 7) part4_461) (ask 126 (leaf 7) (leaf 5))) (ask 196 (ask 35 (leaf 7) (leaf 5)) (ask 6 (leaf 3) (leaf 2)))) (ask 56 (ask 70 (ask 196 (leaf 7) part4_59) (leaf 3)) (ask 19 (leaf 5) (ask 10 (leaf 5) (leaf 3)))))

def part4_609 : Tree :=
  (ask 56 (ask 25 (ask 11 (ask 18 (leaf 7) part4_84) (ask 46 (leaf 7) (leaf 5))) (ask 70 (leaf 7) (ask 1 (leaf 5) (leaf 3)))) (ask 46 (ask 11 (leaf 7) (ask 5 (leaf 5) (leaf 3))) (leaf 5)))

def part4_610 : Tree :=
  (ask 11 (ask 46 (ask 56 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5))

def part4_611 : Tree :=
  (ask 5 (ask 19 (ask 26 (ask 33 (leaf 7) part4_37) (ask 61 (leaf 7) part4_10)) (ask 9 (leaf 7) (ask 54 (leaf 7) (leaf 5)))) (ask 65 (leaf 7) (ask 100 (leaf 7) (leaf 5))))

def part4_612 : Tree :=
  (ask 9 (leaf 7) (ask 114 (leaf 7) (leaf 5)))

def part4_613 : Tree :=
  (ask 205 (leaf 7) (ask 19 (leaf 5) (leaf 3)))

def part4_614 : Tree :=
  (ask 65 (leaf 7) (leaf 5))

def part4_615 : Tree :=
  (ask 23 (ask 79 (ask 30 (ask 12 part4_611 (leaf 7)) (ask 65 part4_130 part4_24)) (ask 44 (ask 100 part4_612 part4_613) (ask 9 part4_54 (leaf 5)))) (ask 168 (ask 44 (ask 30 part4_39 part4_614) (ask 119 (leaf 7) part4_604)) (ask 58 (ask 93 (leaf 7) (leaf 5)) (leaf 5))))

def part4_616 : Tree :=
  (ask 98 (leaf 7) (ask 168 (leaf 7) (leaf 5)))

def part4_617 : Tree :=
  (ask 91 (ask 70 (ask 49 (ask 56 part4_616 part4_485) (ask 84 (leaf 7) (leaf 5))) (ask 196 (ask 35 (leaf 7) (leaf 5)) (ask 8 (leaf 3) (leaf 2)))) (ask 56 (ask 49 (ask 196 (leaf 7) part4_401) (leaf 3)) (ask 22 (leaf 5) (ask 10 (leaf 5) (leaf 3)))))

def part4_618 : Tree :=
  (ask 81 (ask 37 (ask 9 (ask 23 part4_83 part4_4) (ask 44 (leaf 7) (leaf 5))) (ask 112 (leaf 7) (ask 10 (leaf 5) (leaf 3)))) (leaf 7))

def part4_619 : Tree :=
  (ask 56 (leaf 7) (ask 91 (leaf 7) (ask 126 (leaf 7) (ask 16 (leaf 7) (leaf 5)))))

def part4_620 : Tree :=
  (ask 23 (ask 30 (leaf 7) (ask 65 (leaf 7) (leaf 5))) (ask 58 (leaf 7) (leaf 5)))

def part4_621 : Tree :=
  (ask 8 (leaf 3) (leaf 2))

def part4_622 : Tree :=
  (ask 8 (leaf 5) (leaf 2))

def part4_623 : Tree :=
  (ask 6 (leaf 3) (leaf 2))

def part4_624 : Tree :=
  (ask 84 (ask 112 (ask 16 (ask 9 part4_620 part4_594) (ask 91 (leaf 7) part4_401)) (ask 37 (ask 16 (leaf 7) part4_621) (leaf 3))) (ask 79 (ask 16 (ask 44 (leaf 7) part4_622) (leaf 2)) (ask 22 (leaf 5) (ask 10 (leaf 5) part4_623))))

def part4_625 : Tree :=
  (ask 149 (ask 9 (ask 16 (ask 49 (leaf 7) (leaf 5)) (ask 8 (leaf 3) (leaf 2))) (leaf 5)) (leaf 5))

def part4_626 : Tree :=
  (ask 70 (ask 91 (ask 49 (leaf 7) (ask 79 (leaf 7) part4_59)) (ask 16 (ask 37 (leaf 7) (leaf 3)) (leaf 3))) (ask 16 (ask 37 (ask 49 (leaf 7) (leaf 3)) (leaf 3)) (leaf 3)))

def part4_627 : Tree :=
  (ask 18 (ask 1 (leaf 5) (leaf 3)) (leaf 7))

def part4_628 : Tree :=
  (ask 184 (ask 49 (leaf 7) (ask 79 (leaf 7) (ask 11 part4_401 (leaf 7)))) (ask 84 (ask 179 (ask 49 part4_357 (leaf 3)) (ask 49 (leaf 7) part4_627)) (ask 119 (ask 70 part4_210 part4_623) (leaf 5))))

def part4_629 : Tree :=
  (ask 4 (ask 16 (ask 53 (ask 25 part4_590 part4_597) (ask 168 part4_603 part4_605)) (ask 161 (ask 46 part4_607 part4_608) (ask 126 part4_609 part4_610))) (ask 154 (ask 207 (ask 16 part4_615 part4_617) (ask 11 part4_618 part4_619)) (ask 67 (ask 119 part4_624 part4_625) (ask 74 part4_626 part4_628))))

def part4_630 : Tree :=
  (ask 12 (ask 19 (ask 26 (ask 33 (leaf 7) part4_37) (ask 61 (leaf 7) part4_10)) (ask 29 (leaf 7) (ask 54 (leaf 7) (leaf 5)))) (ask 57 (leaf 7) (ask 92 (leaf 7) (leaf 5))))

def part4_631 : Tree :=
  (ask 35 (leaf 7) (ask 11 (leaf 5) (leaf 3)))

def part4_632 : Tree :=
  (ask 1 (ask 50 (ask 15 (ask 5 part4_630 (leaf 7)) (ask 85 (leaf 7) part4_229)) (ask 85 (ask 155 (leaf 7) part4_631) (ask 15 part4_229 (leaf 5)))) (ask 56 (ask 85 (ask 36 (leaf 7) part4_80) (ask 70 (leaf 7) part4_404)) (ask 36 (ask 71 (leaf 7) (leaf 5)) (leaf 5))))

def part4_633 : Tree :=
  (ask 37 (leaf 5) (leaf 3))

def part4_634 : Tree :=
  (ask 20 (leaf 3) (leaf 2))

def part4_635 : Tree :=
  (ask 70 (ask 77 (ask 91 (ask 42 (leaf 7) part4_460) (ask 196 (leaf 7) part4_633)) (ask 42 (ask 112 (leaf 7) (leaf 5)) (leaf 5))) (ask 91 (ask 112 (ask 35 (leaf 7) (leaf 5)) (ask 4 (leaf 5) part4_634)) (leaf 3)))

def part4_636 : Tree :=
  (ask 168 (leaf 7) (ask 203 (leaf 7) (leaf 5)))

def part4_637 : Tree :=
  (ask 99 (ask 56 (ask 70 (ask 42 part4_636 part4_1) (ask 175 (leaf 7) part4_59)) (ask 140 (ask 91 (leaf 7) (leaf 5)) (ask 4 (leaf 3) (leaf 2)))) (leaf 7))

def part4_638 : Tree :=
  (ask 42 (leaf 7) (leaf 2))

def part4_639 : Tree :=
  (ask 56 (ask 50 (ask 168 (ask 203 (leaf 7) (leaf 5)) (leaf 5)) (ask 127 (ask 22 part4_314 part4_638) (leaf 7))) (ask 120 (ask 18 (leaf 3) (ask 32 (leaf 5) part4_310)) (ask 70 (ask 140 (leaf 7) part4_310) (leaf 2))))

def part4_640 : Tree :=
  (ask 84 (ask 35 (ask 49 (ask 42 part4_616 part4_1) (ask 154 (leaf 7) part4_59)) (ask 140 (leaf 7) (ask 8 (leaf 5) (leaf 3)))) (ask 49 (ask 119 (leaf 7) (leaf 5)) (leaf 5)))

def part4_641 : Tree :=
  (ask 84 (leaf 7) (ask 154 (leaf 7) (ask 23 (ask 6 (leaf 5) (leaf 2)) (leaf 7))))

def part4_642 : Tree :=
  (ask 30 (ask 37 (ask 49 (ask 56 (leaf 7) (leaf 5)) (leaf 5)) (leaf 7)) (leaf 7))

def part4_643 : Tree :=
  (ask 10 (leaf 5) (leaf 2))

def part4_644 : Tree :=
  (ask 98 (ask 112 (ask 35 (ask 42 (leaf 7) part4_1) (ask 140 (leaf 7) part4_602)) (ask 77 (ask 42 (leaf 7) part4_643) (leaf 5))) (ask 112 (ask 35 (ask 140 part4_461 part4_310) (leaf 3)) (ask 10 (ask 20 (leaf 5) part4_310) (leaf 2))))

def part4_645 : Tree :=
  (ask 93 (ask 135 (ask 112 (ask 119 (leaf 7) part4_602) (ask 10 (leaf 5) part4_623)) (leaf 7)) (leaf 7))

def part4_646 : Tree :=
  (ask 42 (ask 77 (leaf 7) (ask 58 (ask 5 (leaf 5) (leaf 3)) (leaf 7))) (ask 77 (ask 9 (leaf 5) (leaf 7)) (leaf 5)))

def part4_647 : Tree :=
  (ask 77 (ask 16 (leaf 5) (ask 42 (leaf 7) (ask 4 (leaf 5) (leaf 2)))) (leaf 5))

def part4_648 : Tree :=
  (ask 30 (ask 203 (ask 112 (ask 161 (leaf 7) part4_602) (ask 4 (leaf 5) (leaf 2))) (leaf 3)) (ask 70 (ask 98 (leaf 7) (ask 140 (leaf 7) part4_310)) (ask 42 (ask 98 (leaf 7) (leaf 2)) (leaf 2))))

def part4_649 : Tree :=
  (ask 70 (ask 42 (ask 98 (leaf 7) (ask 4 (leaf 3) (leaf 2))) (leaf 2)) (leaf 2))

def part4_650 : Tree :=
  (ask 12 (leaf 3) (ask 42 (leaf 3) (ask 8 (leaf 5) (ask 4 (leaf 3) (leaf 2)))))

def part4_651 : Tree :=
  (ask 42 (ask 35 (ask 112 (ask 98 (leaf 7) (leaf 3)) (ask 4 (leaf 5) (leaf 2))) (leaf 3)) (ask 17 (ask 4 (ask 8 (leaf 5) (leaf 2)) (leaf 2)) (ask 27 (ask 8 (leaf 5) part4_310) (leaf 5))))

def part4_652 : Tree :=
  (ask 182 (ask 9 (ask 8 (ask 22 part4_632 part4_635) (ask 98 part4_637 part4_639)) (ask 51 (ask 156 part4_640 part4_641) (ask 23 part4_642 (leaf 7)))) (ask 56 (ask 147 (ask 79 part4_644 part4_645) (ask 112 part4_646 part4_647)) (ask 77 (ask 84 part4_648 part4_649) (ask 72 part4_650 part4_651))))

def part4_653 : Tree :=
  (ask 15 (ask 32 (ask 43 (leaf 7) (ask 78 (leaf 7) (leaf 5))) (ask 67 (leaf 7) (leaf 5))) (ask 50 (leaf 7) (leaf 5)))

def part4_654 : Tree :=
  (ask 19 (ask 24 (ask 34 (ask 11 part4_653 part4_355) (leaf 7)) (leaf 7)) (leaf 7))

def part4_655 : Tree :=
  (ask 50 (leaf 7) (ask 60 (leaf 7) (leaf 5)))

def part4_656 : Tree :=
  (ask 60 (ask 50 (leaf 7) (leaf 5)) (leaf 5))

def part4_657 : Tree :=
  (ask 57 (leaf 7) (ask 92 (leaf 7) (leaf 5)))

def part4_658 : Tree :=
  (ask 25 (leaf 7) (ask 37 (leaf 5) (leaf 3)))

def part4_659 : Tree :=
  (ask 67 (leaf 7) (leaf 5))

def part4_660 : Tree :=
  (ask 53 (leaf 7) (ask 123 (leaf 7) (leaf 5)))

def part4_661 : Tree :=
  (ask 8 (ask 22 (ask 25 (ask 9 part4_654 (leaf 7)) (ask 15 part4_655 part4_656)) (ask 32 (ask 85 part4_657 part4_658) (ask 57 part4_659 (leaf 5)))) (ask 88 (ask 32 (ask 25 part4_660 part4_596) (ask 137 (leaf 7) part4_604)) (ask 53 (ask 123 (leaf 7) (leaf 5)) (leaf 5))))

def part4_662 : Tree :=
  (ask 12 (ask 11 (ask 33 (leaf 7) (ask 68 (leaf 7) (leaf 5))) (ask 46 (leaf 7) (leaf 5))) (ask 47 (leaf 7) (leaf 5)))

def part4_663 : Tree :=
  (ask 25 (leaf 7) (ask 13 (leaf 5) (leaf 3)))

def part4_664 : Tree :=
  (ask 25 (leaf 7) (leaf 3))

def part4_665 : Tree :=
  (ask 151 (leaf 7) (ask 10 (leaf 5) (leaf 3)))

def part4_666 : Tree :=
  (ask 81 (leaf 7) (leaf 5))

def part4_667 : Tree :=
  (ask 29 (ask 26 (ask 109 (ask 40 part4_662 part4_663) (ask 19 part4_664 (leaf 3))) (ask 11 (ask 46 (leaf 7) part4_665) (ask 46 part4_666 (leaf 5)))) (ask 91 (leaf 7) (ask 46 (leaf 7) (ask 151 (leaf 7) part4_401))))

def part4_668 : Tree :=
  (ask 175 (ask 91 (ask 42 (ask 84 part4_636 part4_454) (ask 77 (leaf 7) (leaf 5))) (ask 196 (leaf 7) (ask 13 (leaf 5) (leaf 3)))) (ask 91 (ask 112 (leaf 7) (leaf 3)) (leaf 3)))

def part4_669 : Tree :=
  (ask 91 (ask 112 (ask 175 (leaf 7) (ask 13 (leaf 5) (leaf 3))) (leaf 3)) (leaf 3))

def part4_670 : Tree :=
  (ask 17 (leaf 7) (ask 52 (leaf 7) (leaf 5)))

def part4_671 : Tree :=
  (ask 16 (leaf 5) (ask 6 (leaf 3) (leaf 2)))

def part4_672 : Tree :=
  (ask 10 (ask 168 (ask 31 (ask 3 part4_670 part4_267) (ask 91 (leaf 7) part4_59)) (ask 3 (ask 38 (leaf 7) (leaf 5)) (leaf 5))) (ask 91 (ask 17 (ask 70 part4_461 part4_671) (leaf 7)) (ask 70 (ask 112 (leaf 7) (leaf 3)) (leaf 3))))

def part4_673 : Tree :=
  (ask 60 (ask 81 (ask 112 (ask 168 (leaf 7) (leaf 5)) (leaf 3)) (leaf 7)) (leaf 7))

def part4_674 : Tree :=
  (ask 25 (ask 1 (ask 8 (ask 43 (leaf 7) (leaf 5)) (leaf 5)) (ask 22 (leaf 5) (leaf 7))) (ask 11 (ask 32 (ask 1 (leaf 5) (leaf 3)) (leaf 7)) (leaf 7)))

def part4_675 : Tree :=
  (ask 4 (leaf 5) (ask 11 (leaf 5) (ask 25 (leaf 5) (leaf 7))))

def part4_676 : Tree :=
  (ask 168 (leaf 7) (ask 1 (ask 8 (leaf 7) (leaf 5)) (leaf 7)))

def part4_677 : Tree :=
  (ask 203 (ask 91 (ask 42 (ask 84 part4_676 part4_454) (ask 77 (leaf 7) (leaf 5))) (ask 196 (leaf 7) (ask 4 (leaf 5) (leaf 3)))) (ask 168 (ask 1 (ask 8 (leaf 7) (leaf 5)) (leaf 7)) (leaf 5)))

def part4_678 : Tree :=
  (ask 119 (ask 91 (ask 84 (ask 112 part4_461 (leaf 3)) (leaf 5)) (leaf 3)) (ask 10 (leaf 5) (ask 1 (leaf 5) (leaf 3))))

def part4_679 : Tree :=
  (ask 196 (ask 119 (ask 154 (ask 168 (leaf 7) (leaf 5)) (leaf 3)) (ask 5 (leaf 5) (leaf 2))) (leaf 3))

def part4_680 : Tree :=
  (ask 196 (ask 154 (ask 35 (ask 168 (leaf 7) (leaf 5)) (leaf 5)) (ask 22 (leaf 5) (leaf 3))) (leaf 3))

def part4_681 : Tree :=
  (ask 49 (ask 18 (ask 4 (ask 1 part4_661 part4_667) (ask 70 part4_668 part4_669)) (ask 203 (ask 39 part4_672 part4_673) (ask 168 part4_674 part4_675))) (ask 70 (ask 175 (ask 154 part4_677 part4_678) (ask 112 part4_679 (leaf 3))) (ask 91 (ask 112 part4_680 (leaf 3)) (leaf 3))))

def part4_682 : Tree :=
  (ask 64 (leaf 7) (leaf 5))

def part4_683 : Tree :=
  (ask 78 (ask 8 (ask 22 (ask 29 (leaf 7) part4_682) (ask 127 (leaf 7) part4_360)) (ask 113 (leaf 7) (ask 2 (leaf 5) (leaf 3)))) (ask 2 (ask 23 (ask 58 (leaf 7) (leaf 5)) (leaf 5)) (ask 9 (leaf 5) (leaf 7))))

def part4_684 : Tree :=
  (ask 13 (leaf 7) (leaf 5))

def part4_685 : Tree :=
  (ask 49 (ask 92 (ask 91 (ask 6 part4_684 (leaf 7)) (ask 4 (leaf 5) (leaf 3))) (leaf 7)) (ask 91 (ask 112 (leaf 7) (leaf 3)) (leaf 3)))

def part4_686 : Tree :=
  (ask 33 (ask 138 (ask 68 (ask 49 (leaf 7) (leaf 3)) (ask 2 (leaf 5) (leaf 3))) (leaf 5)) (leaf 5))

def part4_687 : Tree :=
  (ask 3 (ask 17 (ask 38 (leaf 7) (ask 11 (leaf 5) (leaf 3))) (leaf 3)) (ask 17 (leaf 5) (ask 77 (ask 10 (leaf 5) (leaf 7)) (ask 11 (leaf 5) (leaf 3)))))

def part4_688 : Tree :=
  (ask 91 (ask 140 (ask 112 (ask 5 part4_6 (leaf 7)) (leaf 3)) (ask 2 (leaf 5) (leaf 2))) (leaf 3))

def part4_689 : Tree :=
  (ask 3 (ask 18 (leaf 3) (ask 1 (leaf 5) (leaf 3))) (ask 4 (leaf 5) (ask 1 (leaf 5) (leaf 3))))

def part4_690 : Tree :=
  (ask 22 (ask 16 (leaf 5) (leaf 3)) (leaf 3))

def part4_691 : Tree :=
  (ask 123 (ask 70 (ask 18 (leaf 7) (leaf 5)) (ask 2 (leaf 3) (leaf 2))) (leaf 5))

def part4_692 : Tree :=
  (ask 8 (ask 1 (ask 10 (leaf 5) (leaf 3)) (leaf 3)) (ask 22 (leaf 5) (ask 10 (leaf 5) (ask 2 (leaf 3) (leaf 2)))))

def part4_693 : Tree :=
  (ask 126 (ask 60 (ask 1 (leaf 5) (leaf 3)) (ask 42 (leaf 7) (leaf 2))) (leaf 2))

def part4_694 : Tree :=
  (ask 93 (ask 18 (leaf 3) (ask 2 (leaf 5) (ask 6 (leaf 3) (leaf 2)))) (ask 18 (ask 1 (leaf 5) (leaf 3)) (leaf 5)))

def part4_695 : Tree :=
  (ask 18 (ask 48 (ask 1 (leaf 5) (leaf 3)) (leaf 5)) (leaf 5))

def part4_696 : Tree :=
  (ask 33 (ask 48 (ask 1 (leaf 5) (leaf 3)) (leaf 5)) (leaf 5))

def part4_697 : Tree :=
  (ask 168 (ask 70 (ask 203 (ask 1 part4_683 part4_685) (ask 5 part4_686 part4_687)) (ask 49 (ask 203 part4_688 part4_689) (ask 1 part4_690 (leaf 3)))) (ask 203 (ask 4 (ask 53 part4_691 (leaf 5)) (ask 32 part4_692 part4_693)) (ask 3 (ask 33 part4_694 part4_695) (ask 18 part4_696 (leaf 5)))))

def part4_698 : Tree :=
  (ask 10 (ask 17 (ask 24 (ask 31 (leaf 7) part4_185) (ask 59 (leaf 7) part4_196)) (ask 57 (leaf 7) (ask 52 (leaf 7) (leaf 5)))) (ask 15 (leaf 7) (ask 50 (leaf 7) (leaf 5))))

def part4_699 : Tree :=
  (ask 78 (ask 29 (ask 8 (ask 3 part4_698 (leaf 7)) (ask 43 (leaf 7) part4_91)) (ask 64 (ask 99 (leaf 7) part4_58) (ask 99 part4_58 (leaf 5)))) (ask 133 (ask 99 (ask 8 (leaf 7) part4_216) (ask 84 (leaf 7) part4_220)) (ask 8 (ask 43 (leaf 7) (leaf 5)) (leaf 5))))

def part4_700 : Tree :=
  (ask 2 (ask 23 (leaf 7) (leaf 5)) (leaf 7))

def part4_701 : Tree :=
  (ask 42 (ask 49 (ask 77 (ask 133 (leaf 7) part4_700) (ask 112 (leaf 7) (leaf 5))) (ask 154 (leaf 7) (ask 13 (leaf 5) (leaf 3)))) (ask 77 (ask 112 (leaf 7) (leaf 5)) (leaf 5)))

def part4_702 : Tree :=
  (ask 133 (leaf 7) (ask 2 (ask 23 (leaf 7) (leaf 5)) (leaf 7)))

def part4_703 : Tree :=
  (ask 196 (ask 49 (ask 42 (ask 56 part4_702 part4_548) (ask 77 (leaf 7) (leaf 5))) (ask 91 (ask 84 (leaf 7) (leaf 5)) (ask 3 (leaf 3) (leaf 2)))) (ask 56 (ask 49 (ask 91 (leaf 7) part4_59) (leaf 3)) (ask 10 (leaf 5) (ask 4 (leaf 5) (leaf 3)))))

def part4_704 : Tree :=
  (ask 91 (leaf 7) (ask 196 (leaf 7) (ask 15 (ask 4 (leaf 5) (leaf 3)) (leaf 7))))

def part4_705 : Tree :=
  (ask 57 (leaf 7) (leaf 5))

def part4_706 : Tree :=
  (ask 154 (ask 1 (ask 8 (ask 22 part4_20 part4_705) (ask 43 (leaf 7) (leaf 5))) (ask 91 (leaf 7) (ask 10 (leaf 5) (leaf 3)))) (ask 1 (ask 22 (leaf 7) (leaf 3)) (leaf 3)))

def part4_707 : Tree :=
  (ask 105 (ask 175 (leaf 7) (ask 36 (ask 13 (leaf 5) (leaf 3)) (leaf 7))) (ask 35 (ask 140 (leaf 7) (leaf 5)) (leaf 5)))

def part4_708 : Tree :=
  (ask 112 (ask 154 (ask 35 (leaf 7) (leaf 5)) (ask 13 (leaf 5) (leaf 3))) (leaf 3))

def part4_709 : Tree :=
  (ask 4 (ask 25 (ask 32 (ask 53 (leaf 7) part4_452) (ask 67 (leaf 7) (leaf 5))) (ask 60 (leaf 7) (leaf 5))) (ask 109 (leaf 7) (ask 10 (leaf 5) (leaf 3))))

def part4_710 : Tree :=
  (ask 35 (ask 56 (leaf 7) (leaf 5)) (ask 1 (leaf 3) (leaf 2)))

def part4_711 : Tree :=
  (ask 1 (ask 8 (ask 43 (leaf 7) (leaf 5)) (leaf 5)) (ask 15 (leaf 5) (leaf 7)))

def part4_712 : Tree :=
  (ask 11 (ask 25 (leaf 5) (leaf 7)) (leaf 7))

def part4_713 : Tree :=
  (ask 78 (ask 49 (ask 43 (leaf 7) (leaf 5)) (ask 5 (leaf 3) (leaf 2))) (leaf 5))

def part4_714 : Tree :=
  (ask 3 (ask 10 (ask 22 (leaf 5) (leaf 3)) (leaf 3)) (ask 19 (leaf 5) (ask 25 (leaf 5) (ask 9 (leaf 3) (leaf 2)))))

def part4_715 : Tree :=
  (ask 105 (ask 57 (ask 10 (leaf 5) (leaf 3)) (ask 35 (leaf 7) (leaf 2))) (leaf 2))

def part4_716 : Tree :=
  (ask 203 (ask 70 (ask 1 (ask 22 part4_699 part4_701) (ask 120 part4_703 part4_704)) (ask 49 (ask 15 part4_706 part4_707) (ask 91 part4_708 (leaf 3)))) (ask 133 (ask 18 (ask 11 part4_709 part4_710) (ask 4 part4_711 part4_712)) (ask 1 (ask 8 part4_713 (leaf 5)) (ask 29 part4_714 part4_715))))

def part4_717 : Tree :=
  (ask 1 (ask 15 (ask 29 (ask 43 (leaf 7) part4_203) (ask 64 (leaf 7) (leaf 5))) (ask 120 (leaf 7) (ask 3 (leaf 5) (leaf 3)))) (ask 91 (leaf 7) (ask 4 (leaf 5) (leaf 3))))

def part4_718 : Tree :=
  (ask 15 (ask 57 (leaf 7) (ask 3 (leaf 5) (leaf 3))) (leaf 3))

def part4_719 : Tree :=
  (ask 2 (ask 23 (ask 58 (leaf 7) (leaf 5)) (leaf 5)) (ask 9 (leaf 5) (leaf 7)))

def part4_720 : Tree :=
  (ask 85 (ask 22 (ask 9 (leaf 5) (leaf 3)) (ask 42 (leaf 7) (leaf 2))) (leaf 7))

def part4_721 : Tree :=
  (ask 1 (ask 58 (ask 9 (leaf 7) (leaf 3)) (ask 4 (leaf 5) (leaf 3))) (leaf 3))

def part4_722 : Tree :=
  (ask 113 (ask 43 (leaf 7) (ask 1 (leaf 5) (leaf 3))) (leaf 5))

def part4_723 : Tree :=
  (ask 22 (leaf 5) (ask 15 (ask 4 (leaf 5) (leaf 3)) (ask 49 (leaf 7) (leaf 3))))

def part4_724 : Tree :=
  (ask 48 (ask 83 (leaf 7) (leaf 5)) (leaf 5))

def part4_725 : Tree :=
  (ask 20 (ask 9 (leaf 5) (leaf 3)) (leaf 7))

def part4_726 : Tree :=
  (ask 68 (ask 23 (leaf 3) (ask 1 (leaf 5) (leaf 2))) (leaf 5))

def part4_727 : Tree :=
  (ask 203 (ask 133 (ask 8 (ask 42 part4_717 part4_718) (ask 36 part4_719 part4_720)) (ask 8 (ask 23 part4_721 part4_722) (ask 1 (leaf 5) part4_723))) (ask 133 (ask 6 (ask 13 part4_724 (leaf 5)) (ask 27 (leaf 5) part4_725)) (ask 8 (ask 38 part4_726 (leaf 5)) (leaf 5))))

def part4_728 : Tree :=
  (ask 73 (leaf 7) (leaf 5))

def part4_729 : Tree :=
  (ask 17 (ask 24 (ask 31 (ask 38 (leaf 7) part4_728) (ask 66 (leaf 7) (leaf 5))) (ask 59 (leaf 7) (leaf 5))) (ask 122 (leaf 7) (ask 8 (leaf 5) (leaf 3))))

def part4_730 : Tree :=
  (ask 112 (ask 35 (leaf 7) (leaf 5)) (ask 2 (leaf 3) (leaf 2)))

def part4_731 : Tree :=
  (ask 1 (ask 8 (ask 43 (leaf 7) (leaf 5)) (leaf 5)) (ask 22 (leaf 5) (leaf 7)))

def part4_732 : Tree :=
  (ask 17 (ask 24 (leaf 5) (leaf 7)) (leaf 7))

def part4_733 : Tree :=
  (ask 93 (ask 23 (leaf 7) (ask 5 (leaf 5) (leaf 3))) (leaf 5))

def part4_734 : Tree :=
  (ask 59 (ask 38 (leaf 7) (ask 5 (leaf 5) (leaf 3))) (leaf 3))

def part4_735 : Tree :=
  (ask 44 (leaf 5) (ask 16 (ask 5 (leaf 5) (leaf 3)) (leaf 7)))

def part4_736 : Tree :=
  (ask 78 (ask 43 (leaf 7) (ask 4 (leaf 5) (leaf 3))) (leaf 5))

def part4_737 : Tree :=
  (ask 10 (ask 73 (leaf 7) (ask 4 (leaf 5) (leaf 3))) (leaf 3))

def part4_738 : Tree :=
  (ask 10 (leaf 5) (ask 17 (ask 4 (leaf 5) (leaf 3)) (leaf 7)))

def part4_739 : Tree :=
  (ask 78 (ask 3 (leaf 3) (ask 1 (leaf 5) (ask 9 (leaf 3) (leaf 2)))) (ask 3 (ask 1 (leaf 5) (leaf 3)) (leaf 5)))

def part4_740 : Tree :=
  (ask 3 (ask 33 (ask 1 (leaf 5) (leaf 3)) (leaf 5)) (leaf 5))

def part4_741 : Tree :=
  (ask 133 (ask 203 (ask 3 (ask 10 part4_729 part4_730) (ask 10 part4_731 part4_732)) (ask 2 (ask 58 part4_733 (leaf 5)) (ask 3 part4_734 part4_735))) (ask 203 (ask 1 (ask 8 part4_736 (leaf 5)) (ask 3 part4_737 part4_738)) (ask 18 (ask 48 part4_739 part4_740) (ask 3 part4_696 (leaf 5)))))

def part4_742 : Tree :=
  (ask 163 (ask 93 (leaf 7) (ask 6 (leaf 5) (leaf 3))) (leaf 5))

def part4_743 : Tree :=
  (ask 8 (ask 22 (leaf 5) (ask 1 (leaf 5) (leaf 3))) (leaf 5))

def part4_744 : Tree :=
  (ask 13 (ask 12 (leaf 5) (ask 4 (leaf 5) (leaf 2))) (leaf 5))

def part4_745 : Tree :=
  (ask 4 (leaf 5) (ask 6 (leaf 5) (leaf 2)))

def part4_746 : Tree :=
  (ask 26 (leaf 5) (ask 20 (leaf 5) (ask 4 (leaf 3) (leaf 2))))

def part4_747 : Tree :=
  (ask 10 (ask 20 (leaf 5) (ask 30 (leaf 5) (leaf 2))) (ask 20 (ask 30 (leaf 5) (leaf 2)) (leaf 2)))

def part4_748 : Tree :=
  (ask 9 (ask 74 (leaf 5) (ask 6 (leaf 3) (leaf 2))) (ask 30 (leaf 5) (ask 37 (leaf 5) (ask 51 (leaf 5) (leaf 7)))))

def part4_749 : Tree :=
  (ask 2 (ask 23 (ask 128 (ask 58 part4_742 part4_743) (ask 3 part4_744 (leaf 5))) (leaf 5)) (ask 44 (ask 3 (ask 13 part4_745 (leaf 5)) (leaf 5)) (ask 16 (ask 13 part4_746 (leaf 5)) (ask 65 part4_747 part4_748))))

def part4_750 : Tree :=
  (ask 28 (ask 5 (ask 1 (ask 2 part4_225 part4_318) (ask 85 part4_398 part4_423)) (ask 35 (ask 12 part4_493 part4_521) (ask 105 part4_554 part4_573))) (ask 63 (ask 133 (ask 2 part4_629 part4_652) (ask 98 part4_681 part4_697)) (ask 98 (ask 168 part4_716 part4_727) (ask 168 part4_741 part4_749))))

def part4_751 : Tree :=
  (ask 115 (leaf 7) (ask 20 (leaf 7) (leaf 5)))

def part4_752 : Tree :=
  (ask 2 (ask 5 (ask 36 (ask 59 (leaf 7) part4_348) (ask 71 (leaf 7) part4_79)) (ask 45 (leaf 7) (ask 80 (leaf 7) part4_751))) (ask 52 (leaf 7) (ask 87 (leaf 7) (ask 122 (leaf 7) part4_35))))

def part4_753 : Tree :=
  (ask 171 (leaf 7) (leaf 5))

def part4_754 : Tree :=
  (ask 31 (ask 28 (ask 13 (ask 18 part4_752 (leaf 7)) (leaf 7)) (ask 63 (leaf 7) (ask 98 (leaf 7) part4_207))) (ask 66 (ask 101 (leaf 7) (ask 136 (leaf 7) part4_753)) (ask 101 (ask 136 (leaf 7) part4_753) (ask 136 part4_753 (leaf 5)))))

def part4_755 : Tree :=
  (ask 169 (leaf 7) (leaf 5))

def part4_756 : Tree :=
  (ask 64 (ask 31 (ask 99 (leaf 7) (ask 134 (leaf 7) part4_755)) (ask 66 (leaf 7) (ask 101 (leaf 7) (leaf 5)))) (ask 99 (ask 134 (leaf 7) (ask 169 (leaf 7) (leaf 5))) (ask 134 (ask 169 (leaf 7) (leaf 5)) (leaf 5))))

def part4_757 : Tree :=
  (ask 162 (leaf 7) (leaf 5))

def part4_758 : Tree :=
  (ask 29 (ask 31 (ask 92 (leaf 7) (ask 127 (leaf 7) part4_757)) (ask 66 (leaf 7) (ask 101 (leaf 7) (leaf 5)))) (ask 64 (leaf 7) (ask 99 (leaf 7) (leaf 5))))

def part4_759 : Tree :=
  (ask 52 (ask 42 (leaf 7) (ask 92 (leaf 7) (leaf 5))) (ask 92 (ask 127 (leaf 7) (leaf 5)) (leaf 5)))

def part4_760 : Tree :=
  (ask 31 (ask 29 (ask 45 (leaf 7) (ask 80 (leaf 7) (leaf 5))) (ask 64 (leaf 7) (leaf 5))) (ask 66 (leaf 7) (leaf 5)))

def part4_761 : Tree :=
  (ask 18 (ask 23 (ask 33 (ask 22 part4_760 part4_705) (leaf 7)) (leaf 7)) (leaf 7))

def part4_762 : Tree :=
  (ask 85 (leaf 7) (ask 190 (leaf 7) (ask 4 (leaf 5) (leaf 3))))

def part4_763 : Tree :=
  (ask 45 (ask 80 (leaf 7) (leaf 5)) (leaf 5))

def part4_764 : Tree :=
  (ask 29 (ask 31 (ask 43 (leaf 7) (ask 78 (leaf 7) (leaf 5))) (ask 66 (leaf 7) (leaf 5))) (ask 64 (leaf 7) (leaf 5)))

def part4_765 : Tree :=
  (ask 12 (ask 27 (ask 32 (ask 10 part4_764 part4_501) (leaf 7)) (leaf 7)) (leaf 7))

def part4_766 : Tree :=
  (ask 143 (leaf 7) (ask 2 (leaf 5) (leaf 3)))

def part4_767 : Tree :=
  (ask 8 (ask 10 (ask 22 (ask 29 part4_754 part4_756) (ask 57 part4_758 part4_759)) (ask 115 (ask 13 part4_761 (leaf 7)) (ask 50 part4_762 part4_763))) (ask 113 (ask 22 (ask 2 part4_765 (leaf 7)) (ask 52 (leaf 7) part4_705)) (ask 73 (ask 38 (leaf 7) part4_766) (ask 38 part4_320 (leaf 5)))))

def part4_768 : Tree :=
  (ask 22 (ask 31 (ask 29 (leaf 7) (ask 64 (leaf 7) (leaf 5))) (ask 66 (leaf 7) (leaf 5))) (ask 57 (leaf 7) (leaf 5)))

def part4_769 : Tree :=
  (ask 18 (ask 23 (ask 33 (ask 10 part4_768 part4_115) (leaf 7)) (leaf 7)) (leaf 7))

def part4_770 : Tree :=
  (ask 204 (leaf 7) (ask 6 (leaf 5) (leaf 3)))

def part4_771 : Tree :=
  (ask 49 (ask 129 (ask 8 (ask 13 part4_769 (leaf 7)) (ask 38 (leaf 7) part4_216)) (ask 29 (ask 99 (leaf 7) part4_770) (ask 64 part4_53 (leaf 5)))) (ask 29 (ask 64 (ask 84 (leaf 7) part4_364) (ask 59 part4_196 (leaf 5))) (ask 59 (ask 64 part4_196 (leaf 5)) (leaf 5))))

def part4_772 : Tree :=
  (ask 69 (leaf 7) (ask 104 (leaf 7) (leaf 5)))

def part4_773 : Tree :=
  (ask 97 (leaf 7) (leaf 5))

def part4_774 : Tree :=
  (ask 6 (ask 20 (ask 27 (ask 34 (leaf 7) part4_772) (ask 62 (leaf 7) part4_773)) (ask 50 (leaf 7) (ask 55 (leaf 7) (leaf 5)))) (ask 36 (leaf 7) (ask 71 (leaf 7) (leaf 5))))

def part4_775 : Tree :=
  (ask 77 (leaf 7) (ask 5 (leaf 5) (leaf 3)))

def part4_776 : Tree :=
  (ask 119 (leaf 7) (ask 2 (leaf 5) (leaf 3)))

def part4_777 : Tree :=
  (ask 29 (ask 92 (ask 8 (ask 13 part4_774 (leaf 7)) (ask 43 (leaf 7) part4_203)) (ask 22 (ask 197 (leaf 7) part4_775) (ask 57 part4_168 (leaf 5)))) (ask 92 (ask 64 (ask 134 (leaf 7) part4_776) (ask 99 part4_58 (leaf 5))) (ask 35 (ask 77 part4_210 part4_286) (leaf 3))))

def part4_778 : Tree :=
  (ask 57 (ask 22 (ask 29 (ask 77 (leaf 7) part4_460) (ask 134 (leaf 7) part4_391)) (ask 92 (ask 127 (leaf 7) (leaf 5)) (leaf 5))) (ask 22 (ask 92 (ask 127 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5)))

def part4_779 : Tree :=
  (ask 12 (ask 19 (ask 26 (ask 33 (leaf 7) part4_37) (ask 61 (leaf 7) part4_10)) (ask 59 (leaf 7) (ask 54 (leaf 7) (leaf 5)))) (ask 52 (leaf 7) (ask 87 (leaf 7) (leaf 5))))

def part4_780 : Tree :=
  (ask 84 (leaf 7) (ask 6 (leaf 5) (leaf 3)))

def part4_781 : Tree :=
  (ask 129 (leaf 7) (leaf 5))

def part4_782 : Tree :=
  (ask 17 (ask 24 (ask 10 (ask 5 part4_779 (leaf 7)) (ask 80 (leaf 7) part4_323)) (ask 59 (ask 129 (leaf 7) part4_780) (ask 94 part4_781 (leaf 5)))) (ask 42 (ask 59 (ask 52 (leaf 7) part4_352) (ask 119 (leaf 7) part4_391)) (ask 52 (ask 87 (leaf 7) (leaf 5)) (leaf 5))))

def part4_783 : Tree :=
  (ask 30 (leaf 5) (leaf 3))

def part4_784 : Tree :=
  (ask 5 (leaf 3) (leaf 2))

def part4_785 : Tree :=
  (ask 147 (ask 35 (ask 84 (ask 105 (leaf 7) part4_427) (ask 189 (leaf 7) part4_783)) (ask 105 (ask 140 (leaf 7) (leaf 5)) (leaf 5))) (ask 84 (ask 105 (ask 42 (leaf 7) (leaf 5)) (ask 9 (leaf 5) part4_784)) (leaf 3)))

def part4_786 : Tree :=
  (ask 175 (ask 24 (ask 10 (ask 17 (leaf 7) part4_335) (ask 45 (leaf 7) (leaf 5))) (ask 84 (leaf 7) (ask 12 (leaf 5) (leaf 3)))) (ask 10 (ask 45 (leaf 7) (leaf 5)) (leaf 5)))

def part4_787 : Tree :=
  (ask 10 (ask 45 (ask 80 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5))

def part4_788 : Tree :=
  (ask 6 (ask 20 (ask 27 (ask 34 (leaf 7) part4_772) (ask 62 (leaf 7) part4_773)) (ask 10 (leaf 7) (ask 55 (leaf 7) (leaf 5)))) (ask 66 (leaf 7) (ask 101 (leaf 7) (leaf 5))))

def part4_789 : Tree :=
  (ask 87 (leaf 7) (ask 122 (leaf 7) (leaf 5)))

def part4_790 : Tree :=
  (ask 122 (leaf 7) (leaf 5))

def part4_791 : Tree :=
  (ask 9 (leaf 3) (leaf 2))

def part4_792 : Tree :=
  (ask 115 (ask 17 (ask 24 (ask 13 part4_788 (leaf 7)) (ask 59 part4_348 part4_349)) (ask 52 (ask 24 part4_789 part4_364) (ask 87 part4_790 (leaf 5)))) (ask 140 (ask 157 (ask 10 part4_359 part4_501) (ask 49 part4_533 part4_791)) (ask 10 (ask 45 (leaf 7) (leaf 5)) (leaf 5))))

def part4_793 : Tree :=
  (ask 42 (ask 196 (leaf 7) (ask 2 (ask 16 (leaf 7) (leaf 5)) (leaf 7))) (ask 77 (leaf 7) (leaf 5)))

def part4_794 : Tree :=
  (ask 2 (ask 16 (leaf 7) (leaf 5)) (leaf 7))

def part4_795 : Tree :=
  (ask 161 (ask 28 (ask 49 (ask 35 part4_793 part4_541) (ask 175 part4_217 part4_791)) (ask 49 (ask 70 (leaf 7) (leaf 3)) (leaf 3))) (ask 196 (ask 35 (ask 49 part4_794 (leaf 2)) (leaf 2)) (ask 13 (leaf 5) (ask 19 (leaf 5) part4_784))))

def part4_796 : Tree :=
  (ask 196 (ask 24 (ask 10 (ask 17 part4_8 part4_335) (ask 45 (leaf 7) (leaf 5))) (ask 84 (leaf 7) (ask 6 (leaf 5) (leaf 3)))) (ask 66 (ask 31 (leaf 7) (ask 4 (leaf 5) (leaf 3))) (leaf 5)))

def part4_797 : Tree :=
  (ask 66 (ask 136 (ask 31 (leaf 7) (ask 5 (leaf 5) (leaf 2))) (leaf 5)) (leaf 5))

def part4_798 : Tree :=
  (ask 126 (ask 10 (ask 17 (ask 24 part4_8 part4_364) (ask 122 (leaf 7) part4_314)) (ask 70 (leaf 7) (ask 4 (leaf 5) (leaf 3)))) (ask 31 (ask 66 (leaf 7) (leaf 5)) (leaf 5)))

def part4_799 : Tree :=
  (ask 161 (leaf 7) (ask 22 (ask 31 (leaf 7) (ask 5 (leaf 5) (leaf 2))) (leaf 7)))

def part4_800 : Tree :=
  (ask 22 (ask 29 (ask 31 (ask 38 (leaf 7) (leaf 5)) (leaf 5)) (leaf 7)) (leaf 7))

def part4_801 : Tree :=
  (ask 1 (ask 15 (ask 17 (ask 24 part4_767 part4_771) (ask 42 part4_777 part4_778)) (ask 70 (ask 45 part4_782 part4_785) (ask 35 part4_786 part4_787))) (ask 8 (ask 126 (ask 31 part4_792 part4_795) (ask 161 part4_796 part4_797)) (ask 78 (ask 183 part4_798 part4_799) (ask 15 part4_800 (leaf 7)))))

def part4_802 : Tree :=
  (ask 5 (ask 19 (ask 26 (ask 33 (leaf 7) part4_37) (ask 61 (leaf 7) part4_10)) (ask 44 (leaf 7) (ask 54 (leaf 7) (leaf 5)))) (ask 30 (leaf 7) (ask 65 (leaf 7) (leaf 5))))

def part4_803 : Tree :=
  (ask 161 (leaf 7) (leaf 5))

def part4_804 : Tree :=
  (ask 23 (ask 16 (ask 2 (ask 12 part4_802 (leaf 7)) (ask 37 (leaf 7) part4_128)) (ask 126 (ask 161 (leaf 7) part4_592) (ask 51 part4_152 (leaf 5)))) (ask 28 (ask 98 (ask 126 (leaf 7) part4_803) (ask 203 (leaf 7) part4_314)) (ask 98 (ask 133 (leaf 7) (leaf 5)) (leaf 5))))

def part4_805 : Tree :=
  (ask 2 (ask 154 (ask 189 (ask 28 part4_546 part4_478) (ask 105 part4_210 part4_784)) (ask 49 (ask 84 (leaf 7) (leaf 5)) (leaf 5))) (ask 49 (leaf 7) (ask 84 (leaf 7) (ask 119 (leaf 7) (leaf 5)))))

def part4_806 : Tree :=
  (ask 105 (ask 42 (ask 28 (ask 49 part4_546 part4_217) (ask 98 (leaf 7) (leaf 5))) (ask 84 (ask 112 (leaf 7) (leaf 5)) (leaf 3))) (ask 42 (ask 189 (leaf 7) (ask 1 (leaf 3) (leaf 2))) (leaf 3)))

def part4_807 : Tree :=
  (ask 42 (ask 49 (ask 133 (ask 112 (leaf 7) (leaf 5)) (leaf 2)) (leaf 2)) (ask 15 (leaf 5) (ask 9 (leaf 5) (ask 5 (leaf 3) (leaf 2)))))

def part4_808 : Tree :=
  (ask 35 (ask 42 (ask 49 (ask 70 part4_546 part4_471) (ask 154 (leaf 7) part4_472)) (ask 147 (leaf 7) (ask 6 (leaf 5) (leaf 3)))) (ask 70 (ask 105 (leaf 7) (leaf 5)) (leaf 5)))

def part4_809 : Tree :=
  (ask 35 (leaf 7) (ask 105 (leaf 7) (ask 175 (leaf 7) (ask 1 (leaf 5) (leaf 2)))))

def part4_810 : Tree :=
  (ask 24 (ask 31 (ask 28 (ask 35 (leaf 7) (leaf 5)) (leaf 5)) (leaf 7)) (leaf 7))

def part4_811 : Tree :=
  (ask 133 (leaf 7) (ask 203 (leaf 7) (leaf 5)))

def part4_812 : Tree :=
  (ask 42 (leaf 7) (leaf 3))

def part4_813 : Tree :=
  (ask 189 (ask 98 (ask 147 (ask 126 part4_811 part4_803) (ask 49 part4_812 (leaf 2))) (ask 133 (ask 203 (leaf 7) (leaf 5)) (leaf 5))) (ask 49 (ask 84 (ask 147 part4_478 part4_784) (leaf 3)) (ask 1 (ask 15 (leaf 5) part4_784) (leaf 2))))

def part4_814 : Tree :=
  (ask 164 (ask 206 (ask 147 (ask 98 (leaf 7) (leaf 5)) (ask 9 (leaf 5) part4_479)) (leaf 7)) (leaf 7))

def part4_815 : Tree :=
  (ask 87 (ask 133 (ask 203 (leaf 7) (leaf 5)) (leaf 5)) (ask 94 (ask 133 (ask 42 (leaf 7) (leaf 3)) (ask 1 (leaf 5) (leaf 2))) (leaf 7)))

def part4_816 : Tree :=
  (ask 133 (ask 203 (ask 17 (leaf 5) (leaf 7)) (leaf 5)) (leaf 5))

def part4_817 : Tree :=
  (ask 28 (leaf 7) (leaf 5))

def part4_818 : Tree :=
  (ask 59 (ask 126 (ask 35 (ask 84 part4_817 (leaf 3)) (ask 1 (leaf 5) (leaf 2))) (leaf 3)) (ask 35 (ask 147 (leaf 7) (ask 189 (leaf 7) part4_784)) (ask 49 (ask 77 (leaf 7) (leaf 2)) (leaf 2))))

def part4_819 : Tree :=
  (ask 31 (leaf 3) (ask 17 (leaf 3) (ask 147 (leaf 7) (ask 5 (leaf 3) (leaf 2)))))

def part4_820 : Tree :=
  (ask 1 (ask 17 (ask 9 (leaf 5) (ask 13 (leaf 3) (leaf 2))) (leaf 2)) (leaf 2))

def part4_821 : Tree :=
  (ask 203 (ask 143 (leaf 3) (ask 31 (ask 9 (leaf 5) (leaf 3)) (ask 35 (leaf 7) (leaf 2)))) (ask 18 (ask 1 (ask 9 (leaf 5) (leaf 2)) (leaf 2)) (ask 8 (ask 9 (leaf 5) part4_479) (leaf 5))))

def part4_822 : Tree :=
  (ask 63 (ask 10 (ask 147 (ask 9 part4_804 part4_805) (ask 77 part4_806 part4_807)) (ask 38 (ask 143 part4_808 part4_809) (ask 17 part4_810 (leaf 7)))) (ask 105 (ask 28 (ask 122 part4_813 part4_814) (ask 98 part4_815 part4_816)) (ask 133 (ask 42 part4_818 part4_819) (ask 108 part4_820 part4_821))))

def part4_823 : Tree :=
  (ask 10 (ask 34 (ask 38 (leaf 7) (ask 73 (leaf 7) (leaf 5))) (ask 69 (leaf 7) (leaf 5))) (ask 45 (leaf 7) (leaf 5)))

def part4_824 : Tree :=
  (ask 41 (leaf 7) (leaf 5))

def part4_825 : Tree :=
  (ask 12 (ask 22 (ask 32 (ask 6 part4_823 part4_824) (leaf 7)) (leaf 7)) (leaf 7))

def part4_826 : Tree :=
  (ask 41 (leaf 7) (ask 66 (leaf 7) (leaf 5)))

def part4_827 : Tree :=
  (ask 66 (ask 41 (leaf 7) (leaf 5)) (leaf 5))

def part4_828 : Tree :=
  (ask 55 (leaf 7) (ask 90 (leaf 7) (leaf 5)))

def part4_829 : Tree :=
  (ask 101 (leaf 7) (ask 5 (leaf 5) (leaf 3)))

def part4_830 : Tree :=
  (ask 34 (leaf 7) (ask 69 (leaf 7) (leaf 5)))

def part4_831 : Tree :=
  (ask 24 (ask 20 (ask 31 (ask 2 part4_825 (leaf 7)) (ask 6 part4_826 part4_827)) (ask 45 (ask 41 part4_828 part4_829) (ask 10 part4_68 (leaf 5)))) (ask 104 (ask 6 (ask 20 part4_830 part4_68) (ask 111 (leaf 7) part4_387)) (ask 34 (ask 69 (leaf 7) (leaf 5)) (leaf 5))))

def part4_832 : Tree :=
  (ask 1 (ask 29 (ask 48 (leaf 7) (ask 83 (leaf 7) (leaf 5))) (ask 64 (leaf 7) (leaf 5))) (ask 36 (leaf 7) (leaf 5)))

def part4_833 : Tree :=
  (ask 90 (leaf 7) (ask 6 (leaf 5) (leaf 3)))

def part4_834 : Tree :=
  (ask 15 (leaf 7) (leaf 3))

def part4_835 : Tree :=
  (ask 153 (leaf 7) (ask 6 (leaf 5) (leaf 3)))

def part4_836 : Tree :=
  (ask 118 (leaf 7) (leaf 5))

def part4_837 : Tree :=
  (ask 17 (ask 8 (ask 132 (ask 15 part4_832 part4_833) (ask 6 part4_834 (leaf 3))) (ask 83 (ask 48 (leaf 7) part4_835) (ask 48 part4_836 (leaf 5)))) (ask 63 (leaf 7) (ask 48 (leaf 7) (ask 153 (leaf 7) part4_211))))

def part4_838 : Tree :=
  (ask 84 (ask 105 (ask 77 (ask 126 (leaf 7) part4_803) (ask 112 (leaf 7) (leaf 5))) (ask 126 (ask 35 (leaf 7) (leaf 5)) (leaf 3))) (ask 105 (ask 189 (leaf 7) (ask 6 (leaf 5) (leaf 3))) (leaf 3)))

def part4_839 : Tree :=
  (ask 84 (ask 105 (ask 126 (ask 28 (leaf 7) (leaf 5)) (leaf 3)) (leaf 3)) (leaf 3))

def part4_840 : Tree :=
  (ask 15 (leaf 5) (ask 5 (leaf 3) (leaf 2)))

def part4_841 : Tree :=
  (ask 9 (ask 98 (ask 30 (ask 16 part4_2 part4_592) (ask 105 (leaf 7) part4_220)) (ask 23 (ask 58 (leaf 7) (leaf 5)) (leaf 5))) (ask 126 (ask 100 (ask 63 part4_210 part4_840) (leaf 7)) (ask 63 (ask 84 (leaf 7) (leaf 3)) (leaf 3))))

def part4_842 : Tree :=
  (ask 63 (leaf 7) (ask 20 (ask 41 (ask 9 (leaf 5) (leaf 3)) (leaf 7)) (leaf 7)))

def part4_843 : Tree :=
  (ask 203 (ask 63 (leaf 7) (ask 34 (ask 6 (leaf 5) (leaf 3)) (leaf 7))) (ask 63 (ask 6 (leaf 5) (leaf 7)) (leaf 5)))

def part4_844 : Tree :=
  (ask 63 (ask 203 (ask 6 (leaf 5) (leaf 7)) (leaf 5)) (leaf 5))

def part4_845 : Tree :=
  (ask 77 (ask 126 (ask 28 (ask 112 (leaf 7) part4_426) (ask 98 (leaf 7) (leaf 5))) (ask 84 (ask 161 (leaf 7) (leaf 5)) (ask 2 (leaf 3) (leaf 2)))) (ask 112 (ask 147 (leaf 7) (leaf 5)) (leaf 5)))

def part4_846 : Tree :=
  (ask 98 (ask 126 (ask 147 (ask 28 (leaf 7) (leaf 5)) (ask 6 (leaf 5) (leaf 3))) (leaf 3)) (ask 9 (leaf 5) (ask 6 (leaf 5) (leaf 3))))

def part4_847 : Tree :=
  (ask 63 (ask 84 (ask 77 (leaf 7) (leaf 5)) (ask 3 (leaf 5) (leaf 3))) (ask 6 (ask 15 (leaf 5) (leaf 3)) (leaf 3)))

def part4_848 : Tree :=
  (ask 189 (ask 63 (ask 35 (ask 77 (leaf 7) (leaf 5)) (leaf 5)) (ask 6 (leaf 5) (leaf 3))) (leaf 3))

def part4_849 : Tree :=
  (ask 42 (ask 13 (ask 27 (ask 3 part4_831 part4_837) (ask 63 part4_838 part4_839)) (ask 28 (ask 62 part4_841 part4_842) (ask 98 part4_843 part4_844))) (ask 105 (ask 189 (ask 63 part4_845 part4_846) (ask 126 part4_847 (leaf 3))) (ask 84 (ask 126 part4_848 (leaf 3)) (leaf 3))))

def part4_850 : Tree :=
  (ask 28 (ask 30 (ask 16 (ask 23 (leaf 7) part4_4) (ask 51 (leaf 7) (leaf 5))) (ask 105 (leaf 7) (ask 3 (leaf 5) (leaf 3)))) (ask 93 (ask 58 (leaf 7) (ask 1 (leaf 5) (leaf 3))) (leaf 5)))

def part4_851 : Tree :=
  (ask 126 (ask 100 (ask 63 (ask 49 (leaf 7) (leaf 5)) (ask 15 (leaf 5) part4_479)) (leaf 7)) (ask 63 (ask 84 (leaf 7) (leaf 3)) (leaf 3)))

def part4_852 : Tree :=
  (ask 105 (ask 63 (ask 77 (leaf 7) (leaf 5)) (ask 6 (leaf 5) (leaf 3))) (leaf 3))

def part4_853 : Tree :=
  (ask 63 (ask 1 (ask 8 (leaf 7) (leaf 5)) (leaf 7)) (ask 15 (leaf 5) (ask 9 (leaf 5) (ask 1 (leaf 3) (leaf 2)))))

def part4_854 : Tree :=
  (ask 5 (ask 13 (leaf 3) (ask 9 (leaf 5) (ask 1 (leaf 3) (leaf 2)))) (ask 11 (ask 9 (leaf 5) (ask 1 (leaf 3) (leaf 2))) (leaf 2)))

def part4_855 : Tree :=
  (ask 38 (ask 23 (leaf 3) (ask 1 (leaf 5) (leaf 2))) (leaf 5))

def part4_856 : Tree :=
  (ask 13 (ask 48 (leaf 7) (ask 9 (leaf 5) (leaf 3))) (leaf 5))

def part4_857 : Tree :=
  (ask 42 (ask 63 (leaf 7) (ask 9 (leaf 5) (leaf 3))) (leaf 3))

def part4_858 : Tree :=
  (ask 88 (ask 13 (leaf 3) (ask 1 (leaf 5) (leaf 2))) (leaf 5))

def part4_859 : Tree :=
  (ask 38 (ask 6 (leaf 5) (leaf 3)) (leaf 5))

def part4_860 : Tree :=
  (ask 98 (ask 203 (ask 42 (ask 9 part4_850 part4_851) (ask 84 part4_852 (leaf 3))) (ask 28 (ask 105 part4_853 part4_854) (ask 8 part4_855 (leaf 5)))) (ask 28 (ask 203 (ask 6 part4_856 part4_857) (ask 58 part4_858 (leaf 5))) (ask 8 (ask 23 part4_859 (leaf 5)) (leaf 5))))

def part4_861 : Tree :=
  (ask 3 (ask 17 (ask 24 (ask 31 (leaf 7) part4_185) (ask 59 (leaf 7) part4_196)) (ask 42 (leaf 7) (ask 52 (leaf 7) (leaf 5)))) (ask 28 (leaf 7) (ask 63 (leaf 7) (leaf 5))))

def part4_862 : Tree :=
  (ask 28 (leaf 7) (ask 1 (leaf 5) (leaf 3)))

def part4_863 : Tree :=
  (ask 12 (ask 103 (ask 5 (ask 10 part4_861 (leaf 7)) (ask 40 (leaf 7) part4_65)) (ask 138 (ask 208 (leaf 7) part4_862) (ask 68 part4_230 (leaf 5)))) (ask 82 (ask 117 (ask 68 (leaf 7) part4_77) (ask 42 (leaf 7) part4_220)) (ask 47 (ask 117 (leaf 7) (leaf 5)) (leaf 5))))

def part4_864 : Tree :=
  (ask 26 (leaf 7) (leaf 5))

def part4_865 : Tree :=
  (ask 13 (ask 6 (ask 82 (ask 26 (leaf 7) part4_10) (ask 97 (leaf 7) part4_472)) (ask 26 (ask 96 (leaf 7) (leaf 5)) (leaf 5))) (ask 112 (ask 27 (ask 103 part4_864 part4_360) (leaf 7)) (ask 40 (ask 82 (leaf 7) (leaf 3)) (leaf 3))))

def part4_866 : Tree :=
  (ask 96 (ask 133 (ask 12 (ask 196 (leaf 7) part4_13) (ask 47 (leaf 7) (leaf 5))) (ask 61 (ask 28 (leaf 7) (leaf 5)) (ask 3 (leaf 3) (leaf 2)))) (ask 61 (ask 131 (leaf 7) (leaf 5)) (leaf 5)))

def part4_867 : Tree :=
  (ask 61 (ask 96 (ask 131 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5))

def part4_868 : Tree :=
  (ask 83 (leaf 7) (leaf 5))

def part4_869 : Tree :=
  (ask 13 (ask 76 (ask 6 (ask 48 (leaf 7) part4_868) (ask 111 (leaf 7) part4_220)) (ask 6 (ask 41 (leaf 7) (leaf 5)) (leaf 5))) (ask 168 (ask 133 (ask 161 (leaf 7) (leaf 5)) (ask 25 (leaf 5) part4_409)) (leaf 5)))

def part4_870 : Tree :=
  (ask 125 (ask 189 (ask 42 (ask 28 part4_803 (leaf 5)) (ask 9 (leaf 5) (leaf 3))) (ask 5 (leaf 3) (ask 1 (leaf 3) (leaf 2)))) (ask 49 (ask 63 (leaf 7) (ask 105 (leaf 7) part4_479)) (ask 63 (ask 77 (leaf 7) (leaf 2)) (leaf 2))))

def part4_871 : Tree :=
  (ask 133 (ask 63 (ask 161 (leaf 7) (leaf 5)) (ask 12 (leaf 5) (leaf 3))) (ask 5 (leaf 5) (ask 15 (leaf 5) (leaf 2))))

def part4_872 : Tree :=
  (ask 84 (ask 161 (leaf 7) (ask 2 (ask 16 (leaf 7) (leaf 5)) (leaf 7))) (ask 119 (leaf 7) (leaf 5)))

def part4_873 : Tree :=
  (ask 16 (leaf 7) (leaf 5))

def part4_874 : Tree :=
  (ask 28 (ask 196 (ask 42 (ask 63 part4_872 part4_478) (ask 147 (leaf 7) part4_220)) (ask 161 (ask 2 part4_873 (leaf 7)) (leaf 5))) (ask 63 (ask 133 (ask 161 (leaf 7) (leaf 5)) (ask 4 (leaf 5) (leaf 3))) (leaf 5)))

def part4_875 : Tree :=
  (ask 189 (ask 112 (ask 28 (ask 84 part4_803 (leaf 5)) (ask 22 (leaf 5) (leaf 3))) (leaf 3)) (ask 25 (leaf 5) (ask 37 (leaf 5) (ask 11 (leaf 3) (leaf 2)))))

def part4_876 : Tree :=
  (ask 28 (ask 63 (ask 49 (ask 161 (leaf 7) (leaf 5)) (ask 13 (leaf 5) part4_409)) (leaf 2)) (ask 23 (leaf 3) (ask 25 (leaf 5) (ask 3 (leaf 3) (leaf 2)))))

def part4_877 : Tree :=
  (ask 11 (leaf 3) (ask 17 (leaf 3) (ask 3 (leaf 3) (leaf 2))))

def part4_878 : Tree :=
  (ask 47 (ask 175 (ask 28 (ask 49 part4_803 (leaf 5)) (ask 10 (leaf 5) (leaf 3))) (ask 11 (leaf 3) (ask 3 (leaf 3) (leaf 2)))) (ask 63 (ask 49 (leaf 7) (ask 133 (leaf 7) part4_409)) (ask 49 (ask 105 (leaf 7) (leaf 2)) (leaf 2))))

def part4_879 : Tree :=
  (ask 49 (leaf 7) (ask 133 (leaf 7) (ask 175 (leaf 7) (ask 3 (leaf 3) (leaf 2)))))

def part4_880 : Tree :=
  (ask 119 (ask 49 (leaf 7) (ask 133 (leaf 7) (ask 3 (leaf 3) (leaf 2)))) (ask 49 (ask 105 (leaf 7) (leaf 2)) (leaf 2)))

def part4_881 : Tree :=
  (ask 49 (ask 105 (ask 119 (leaf 7) (leaf 2)) (leaf 2)) (leaf 2))

def part4_882 : Tree :=
  (ask 19 (ask 33 (ask 161 (ask 61 part4_863 part4_865) (ask 26 part4_866 part4_867)) (ask 98 (ask 27 part4_869 part4_870) (ask 28 part4_871 (leaf 5)))) (ask 5 (ask 175 (ask 49 part4_874 part4_875) (ask 112 part4_876 part4_877)) (ask 77 (ask 110 part4_878 part4_879) (ask 63 part4_880 part4_881))))

def part4_883 : Tree :=
  (ask 161 (ask 28 (ask 70 (ask 196 (leaf 7) part4_794) (ask 105 (leaf 7) (leaf 5))) (ask 98 (leaf 7) (leaf 5))) (ask 196 (ask 3 (ask 31 (leaf 7) (leaf 5)) (leaf 7)) (leaf 5)))

def part4_884 : Tree :=
  (ask 140 (ask 105 (ask 196 (leaf 7) (ask 10 (leaf 5) (leaf 3))) (ask 3 (leaf 5) (leaf 2))) (leaf 5))

def part4_885 : Tree :=
  (ask 119 (ask 105 (ask 28 (ask 161 (leaf 7) (leaf 5)) (leaf 5)) (ask 17 (leaf 5) (leaf 2))) (leaf 2))

def part4_886 : Tree :=
  (ask 9 (leaf 5) (ask 39 (leaf 5) (ask 1 (leaf 3) (leaf 2))))

def part4_887 : Tree :=
  (ask 28 (ask 175 (ask 84 (ask 161 (leaf 7) (leaf 5)) (leaf 5)) (ask 13 (leaf 5) (ask 5 (leaf 3) (leaf 2)))) (leaf 3))

def part4_888 : Tree :=
  (ask 27 (ask 37 (leaf 5) (ask 3 (leaf 3) (leaf 2))) (leaf 2))

def part4_889 : Tree :=
  (ask 11 (ask 17 (leaf 3) (leaf 2)) (leaf 2))

def part4_890 : Tree :=
  (ask 63 (ask 42 (ask 70 (ask 161 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5)) (ask 9 (leaf 5) (leaf 2)))

def part4_891 : Tree :=
  (ask 1 (ask 3 (leaf 3) (leaf 2)) (leaf 2))

def part4_892 : Tree :=
  (ask 9 (ask 15 (leaf 3) (leaf 2)) (leaf 2))

def part4_893 : Tree :=
  (ask 77 (ask 49 (ask 63 (ask 175 part4_883 part4_884) (ask 168 part4_885 part4_886)) (ask 147 (ask 63 part4_887 part4_888) (ask 5 part4_889 (leaf 2)))) (ask 189 (ask 49 (ask 119 part4_890 part4_891) (ask 3 part4_892 (leaf 2))) (leaf 2)))

def part4_894 : Tree :=
  (ask 51 (ask 16 (ask 23 (ask 30 (leaf 7) part4_614) (ask 58 (leaf 7) (leaf 5))) (ask 121 (leaf 7) (ask 10 (leaf 5) (leaf 3)))) (ask 3 (ask 31 (ask 66 (leaf 7) (leaf 5)) (leaf 5)) (ask 10 (leaf 5) (leaf 7))))

def part4_895 : Tree :=
  (ask 58 (ask 51 (ask 23 (leaf 7) (leaf 5)) (ask 15 (leaf 5) (ask 1 (leaf 3) (leaf 2)))) (leaf 5))

def part4_896 : Tree :=
  (ask 31 (leaf 7) (leaf 5))

def part4_897 : Tree :=
  (ask 105 (ask 63 (ask 49 (ask 3 part4_896 (leaf 7)) (leaf 5)) (ask 12 (leaf 5) (leaf 3))) (ask 5 (leaf 3) (ask 1 (leaf 3) (leaf 2))))

def part4_898 : Tree :=
  (ask 49 (ask 63 (leaf 7) (ask 105 (leaf 7) (ask 1 (leaf 3) (leaf 2)))) (ask 35 (ask 63 (leaf 7) (leaf 2)) (leaf 2)))

def part4_899 : Tree :=
  (ask 63 (ask 77 (ask 2 (ask 16 (leaf 7) (leaf 5)) (leaf 7)) (leaf 5)) (ask 9 (leaf 5) (leaf 3)))

def part4_900 : Tree :=
  (ask 5 (leaf 3) (ask 1 (leaf 3) (leaf 2)))

def part4_901 : Tree :=
  (ask 12 (ask 28 (ask 81 (leaf 7) (ask 3 (leaf 5) (leaf 3))) (ask 10 (leaf 5) (leaf 3))) (leaf 3))

def part4_902 : Tree :=
  (ask 54 (leaf 5) (ask 63 (ask 46 (leaf 7) (leaf 5)) (ask 9 (leaf 5) (leaf 3))))

def part4_903 : Tree :=
  (ask 10 (ask 12 (leaf 5) (leaf 3)) (leaf 3))

def part4_904 : Tree :=
  (ask 15 (leaf 5) (ask 9 (leaf 5) (leaf 3)))

def part4_905 : Tree :=
  (ask 82 (ask 131 (ask 28 (leaf 7) (leaf 3)) (ask 9 (leaf 5) (leaf 2))) (leaf 3))

def part4_906 : Tree :=
  (ask 4 (leaf 5) (ask 32 (ask 22 (leaf 5) (leaf 3)) (leaf 7)))

def part4_907 : Tree :=
  (ask 196 (ask 42 (ask 9 (ask 63 part4_894 part4_895) (ask 65 part4_897 part4_898)) (ask 84 (ask 105 part4_899 part4_900) (leaf 3))) (ask 11 (ask 4 (ask 26 part4_901 part4_902) (ask 26 (leaf 3) part4_903)) (ask 25 (ask 26 part4_904 (leaf 5)) (ask 26 part4_905 part4_906))))

def part4_908 : Tree :=
  (ask 37 (ask 23 (ask 51 (leaf 7) (leaf 5)) (ask 5 (leaf 5) (leaf 2))) (leaf 2))

def part4_909 : Tree :=
  (ask 39 (leaf 5) (ask 15 (leaf 5) (ask 1 (leaf 3) (leaf 2))))

def part4_910 : Tree :=
  (ask 19 (leaf 5) (ask 25 (leaf 5) (ask 5 (leaf 3) (leaf 2))))

def part4_911 : Tree :=
  (ask 19 (leaf 5) (ask 5 (leaf 5) (leaf 2)))

def part4_912 : Tree :=
  (ask 17 (ask 15 (leaf 5) (ask 11 (leaf 3) (leaf 2))) (leaf 2))

def part4_913 : Tree :=
  (ask 23 (ask 11 (leaf 3) (ask 3 (leaf 5) (ask 5 (leaf 3) (leaf 2)))) (ask 5 (ask 27 (leaf 5) (ask 11 (leaf 3) (leaf 2))) (leaf 2)))

def part4_914 : Tree :=
  (ask 116 (ask 15 (leaf 5) (ask 5 (leaf 3) (leaf 2))) (leaf 5))

def part4_915 : Tree :=
  (ask 27 (leaf 5) (ask 15 (leaf 5) (ask 1 (leaf 3) (leaf 2))))

def part4_916 : Tree :=
  (ask 5 (ask 15 (leaf 5) (ask 25 (leaf 5) (leaf 2))) (ask 15 (ask 25 (leaf 5) (leaf 2)) (leaf 2)))

def part4_917 : Tree :=
  (ask 2 (ask 27 (leaf 5) (ask 5 (leaf 3) (leaf 2))) (ask 23 (leaf 5) (ask 44 (leaf 5) (ask 65 (leaf 5) (leaf 7)))))

def part4_918 : Tree :=
  (ask 9 (ask 86 (ask 16 (ask 156 part4_908 part4_909) (ask 26 part4_910 (leaf 5))) (ask 6 (ask 16 part4_911 (leaf 5)) (leaf 5))) (ask 86 (ask 6 (ask 5 part4_912 (leaf 2)) (ask 26 part4_913 part4_914)) (ask 37 (ask 16 part4_915 (leaf 5)) (ask 30 part4_916 part4_917))))

def part4_919 : Tree :=
  (ask 10 (ask 17 (ask 24 (ask 31 (leaf 7) part4_185) (ask 59 (leaf 7) part4_196)) (ask 37 (leaf 7) (ask 52 (leaf 7) (leaf 5)))) (ask 65 (leaf 7) (ask 100 (leaf 7) (leaf 5))))

def part4_920 : Tree :=
  (ask 121 (leaf 7) (leaf 5))

def part4_921 : Tree :=
  (ask 30 (ask 16 (ask 28 (ask 3 part4_919 (leaf 7)) (ask 98 (leaf 7) part4_207)) (ask 51 (ask 86 (leaf 7) part4_920) (ask 86 part4_920 (leaf 5)))) (ask 65 (ask 51 (ask 100 (leaf 7) part4_600) (ask 156 (leaf 7) part4_508)) (ask 100 (ask 135 (leaf 7) (leaf 5)) (leaf 5))))

def part4_922 : Tree :=
  (ask 168 (ask 65 (ask 16 (ask 58 (leaf 7) part4_52) (ask 51 (leaf 7) (leaf 5))) (ask 35 (leaf 7) (ask 8 (leaf 5) (leaf 3)))) (ask 58 (ask 93 (leaf 7) (leaf 5)) (leaf 5)))

def part4_923 : Tree :=
  (ask 42 (ask 15 (ask 1 (ask 8 part4_26 part4_216) (ask 36 (leaf 7) (leaf 5))) (ask 105 (leaf 7) (ask 3 (leaf 5) (leaf 3)))) (ask 15 (ask 36 (leaf 7) (leaf 3)) (leaf 3)))

def part4_924 : Tree :=
  (ask 119 (ask 84 (leaf 7) (ask 189 (leaf 7) (ask 3 (leaf 5) (leaf 3)))) (ask 49 (ask 84 (leaf 7) (leaf 5)) (leaf 5)))

def part4_925 : Tree :=
  (ask 3 (ask 31 (leaf 7) (leaf 5)) (leaf 7))

def part4_926 : Tree :=
  (ask 42 (ask 35 (ask 28 (ask 126 (leaf 7) part4_925) (ask 98 (leaf 7) (leaf 5))) (ask 140 (leaf 7) (ask 8 (leaf 5) (leaf 3)))) (ask 126 (ask 112 (leaf 7) (leaf 5)) (ask 8 (leaf 3) (leaf 2))))

def part4_927 : Tree :=
  (ask 42 (ask 35 (ask 182 (leaf 7) (ask 8 (leaf 5) (leaf 3))) (leaf 3)) (ask 29 (leaf 5) (ask 5 (leaf 5) (leaf 3))))

def part4_928 : Tree :=
  (ask 16 (ask 77 (ask 49 (leaf 7) (leaf 5)) (ask 8 (leaf 5) (leaf 3))) (leaf 7))

def part4_929 : Tree :=
  (ask 96 (ask 26 (ask 12 (ask 19 (leaf 7) part4_194) (ask 47 (leaf 7) (leaf 5))) (ask 131 (leaf 7) (ask 2 (leaf 5) (leaf 3)))) (ask 2 (ask 16 (ask 51 (leaf 7) (leaf 5)) (leaf 5)) (ask 9 (leaf 5) (leaf 7))))

def part4_930 : Tree :=
  (ask 182 (ask 54 (ask 35 (ask 10 part4_896 (leaf 7)) (ask 17 (leaf 5) part4_479)) (leaf 7)) (ask 35 (ask 77 (leaf 7) (leaf 3)) (leaf 3)))

def part4_931 : Tree :=
  (ask 77 (ask 203 (ask 3 (ask 31 (leaf 7) (leaf 5)) (leaf 7)) (ask 29 (leaf 5) (leaf 3))) (leaf 3))

def part4_932 : Tree :=
  (ask 2 (ask 36 (ask 8 (leaf 7) (leaf 3)) (ask 3 (leaf 5) (leaf 3))) (leaf 3))

def part4_933 : Tree :=
  (ask 106 (ask 71 (leaf 7) (ask 2 (leaf 5) (leaf 3))) (leaf 5))

def part4_934 : Tree :=
  (ask 29 (leaf 5) (ask 15 (ask 2 (leaf 5) (leaf 3)) (ask 35 (leaf 7) (leaf 3))))

def part4_935 : Tree :=
  (ask 161 (ask 2 (ask 9 (ask 23 part4_921 part4_922) (ask 29 part4_923 part4_924)) (ask 79 (ask 77 part4_926 part4_927) (ask 30 part4_928 (leaf 7)))) (ask 126 (ask 98 (ask 5 part4_929 part4_930) (ask 35 part4_931 (leaf 3))) (ask 1 (ask 16 part4_932 part4_933) (ask 8 (leaf 5) part4_934))))

def part4_936 : Tree :=
  (ask 203 (ask 30 (ask 16 (ask 23 (leaf 7) part4_4) (ask 51 (leaf 7) (leaf 5))) (ask 105 (leaf 7) (ask 3 (leaf 5) (leaf 3)))) (ask 23 (ask 58 (leaf 7) (leaf 5)) (leaf 5)))

def part4_937 : Tree :=
  (ask 156 (ask 23 (ask 16 (leaf 7) (leaf 5)) (ask 5 (leaf 5) (ask 3 (leaf 3) (leaf 2)))) (leaf 5))

def part4_938 : Tree :=
  (ask 105 (ask 84 (ask 28 (ask 126 (leaf 7) (leaf 5)) (leaf 5)) (ask 12 (leaf 5) (leaf 3))) (ask 1 (leaf 3) (ask 5 (leaf 3) (leaf 2))))

def part4_939 : Tree :=
  (ask 35 (ask 105 (leaf 7) (ask 147 (leaf 7) (ask 1 (leaf 3) (leaf 2)))) (ask 49 (ask 77 (leaf 7) (leaf 2)) (leaf 2)))

def part4_940 : Tree :=
  (ask 126 (ask 28 (ask 77 (leaf 7) (leaf 5)) (leaf 5)) (ask 9 (leaf 5) (leaf 3)))

def part4_941 : Tree :=
  (ask 1 (leaf 3) (ask 5 (leaf 3) (leaf 2)))

def part4_942 : Tree :=
  (ask 42 (ask 8 (ask 6 (leaf 7) (ask 3 (leaf 5) (leaf 3))) (ask 29 (leaf 5) (leaf 3))) (leaf 3))

def part4_943 : Tree :=
  (ask 15 (leaf 5) (ask 126 (ask 28 (leaf 7) (leaf 5)) (ask 9 (leaf 5) (leaf 3))))

def part4_944 : Tree :=
  (ask 2 (ask 9 (leaf 5) (leaf 3)) (leaf 3))

def part4_945 : Tree :=
  (ask 118 (leaf 3) (ask 168 (leaf 7) (ask 9 (leaf 5) (leaf 3))))

def part4_946 : Tree :=
  (ask 58 (ask 5 (leaf 5) (ask 1 (leaf 3) (leaf 2))) (leaf 5))

def part4_947 : Tree :=
  (ask 58 (ask 2 (leaf 5) (leaf 3)) (leaf 5))

def part4_948 : Tree :=
  (ask 98 (ask 42 (ask 9 (ask 161 part4_936 part4_937) (ask 205 part4_938 part4_939)) (ask 84 (ask 105 part4_940 part4_941) (leaf 3))) (ask 13 (ask 20 (ask 43 part4_942 part4_943) (ask 28 (leaf 3) part4_944)) (ask 28 (ask 133 part4_945 part4_946) (ask 43 part4_947 (leaf 5)))))

def part4_949 : Tree :=
  (ask 76 (leaf 7) (leaf 5))

def part4_950 : Tree :=
  (ask 20 (ask 27 (ask 34 (ask 41 (leaf 7) part4_949) (ask 69 (leaf 7) (leaf 5))) (ask 62 (leaf 7) (leaf 5))) (ask 125 (leaf 7) (ask 2 (leaf 5) (leaf 3))))

def part4_951 : Tree :=
  (ask 49 (ask 28 (leaf 7) (leaf 5)) (ask 5 (leaf 3) (leaf 2)))

def part4_952 : Tree :=
  (ask 2 (ask 16 (ask 51 (leaf 7) (leaf 5)) (leaf 5)) (ask 9 (leaf 5) (leaf 7)))

def part4_953 : Tree :=
  (ask 20 (ask 27 (leaf 5) (leaf 7)) (leaf 7))

def part4_954 : Tree :=
  (ask 133 (ask 2 (ask 16 (leaf 7) (leaf 5)) (leaf 7)) (ask 9 (leaf 5) (leaf 2)))

def part4_955 : Tree :=
  (ask 9 (leaf 5) (ask 1 (leaf 3) (leaf 2)))

def part4_956 : Tree :=
  (ask 36 (ask 63 (ask 1 (leaf 7) (leaf 5)) (ask 5 (leaf 5) (leaf 2))) (leaf 5))

def part4_957 : Tree :=
  (ask 105 (ask 61 (ask 35 (leaf 7) (leaf 3)) (ask 9 (leaf 5) (leaf 2))) (leaf 2))

def part4_958 : Tree :=
  (ask 17 (ask 15 (leaf 5) (leaf 2)) (leaf 2))

def part4_959 : Tree :=
  (ask 35 (leaf 5) (ask 17 (leaf 5) (ask 1 (leaf 3) (leaf 2))))

def part4_960 : Tree :=
  (ask 27 (ask 17 (leaf 5) (ask 29 (leaf 5) (ask 1 (leaf 3) (leaf 2)))) (ask 9 (ask 17 (leaf 5) (leaf 2)) (leaf 2)))

def part4_961 : Tree :=
  (ask 119 (ask 19 (ask 29 (leaf 5) (leaf 3)) (leaf 7)) (ask 2 (ask 1 (leaf 3) (leaf 2)) (leaf 3)))

def part4_962 : Tree :=
  (ask 161 (ask 63 (ask 6 (ask 13 part4_950 part4_951) (ask 13 part4_952 part4_953)) (ask 168 (ask 35 part4_954 (leaf 2)) (ask 8 part4_955 (leaf 5)))) (ask 26 (ask 19 (ask 29 part4_956 part4_957) (ask 5 part4_958 (leaf 2))) (ask 5 (ask 6 part4_959 (leaf 5)) (ask 152 part4_960 part4_961))))

def part4_963 : Tree :=
  (ask 23 (ask 86 (leaf 7) (leaf 5)) (ask 2 (leaf 5) (leaf 3)))

def part4_964 : Tree :=
  (ask 24 (leaf 5) (ask 12 (leaf 5) (leaf 3)))

def part4_965 : Tree :=
  (ask 27 (leaf 5) (ask 1 (leaf 3) (leaf 2)))

def part4_966 : Tree :=
  (ask 27 (leaf 5) (ask 57 (leaf 5) (ask 1 (leaf 3) (leaf 2))))

def part4_967 : Tree :=
  (ask 17 (ask 27 (leaf 5) (leaf 2)) (leaf 2))

def part4_968 : Tree :=
  (ask 12 (ask 27 (leaf 5) (leaf 3)) (leaf 3))

def part4_969 : Tree :=
  (ask 44 (ask 39 (leaf 5) (ask 5 (leaf 3) (leaf 2))) (ask 58 (ask 3 (leaf 5) (leaf 3)) (ask 30 (leaf 5) (leaf 7))))

def part4_970 : Tree :=
  (ask 9 (ask 16 (ask 121 (ask 51 part4_963 part4_964) (ask 6 part4_911 (leaf 5))) (leaf 5)) (ask 135 (ask 16 (ask 15 (leaf 5) part4_965) (leaf 5)) (ask 72 (ask 37 part4_966 part4_967) (ask 37 part4_968 part4_969))))

def part4_971 : Tree :=
  (ask 9 (ask 58 (ask 30 (ask 51 (leaf 7) part4_920) (ask 65 (leaf 7) (leaf 5))) (ask 163 (leaf 7) (ask 1 (leaf 5) (leaf 3)))) (ask 51 (ask 44 (leaf 7) (leaf 5)) (ask 1 (leaf 3) (leaf 2))))

def part4_972 : Tree :=
  (ask 23 (ask 58 (leaf 7) (leaf 5)) (leaf 5))

def part4_973 : Tree :=
  (ask 9 (ask 51 (ask 23 (leaf 7) (leaf 5)) (ask 15 (leaf 5) (leaf 3))) (leaf 3))

def part4_974 : Tree :=
  (ask 12 (leaf 5) (ask 9 (leaf 5) (leaf 3)))

def part4_975 : Tree :=
  (ask 79 (ask 58 (ask 121 (leaf 7) (leaf 5)) (ask 10 (leaf 5) (leaf 3))) (leaf 3))

def part4_976 : Tree :=
  (ask 22 (leaf 5) (ask 4 (leaf 5) (leaf 3)))

def part4_977 : Tree :=
  (ask 26 (ask 41 (leaf 3) (ask 4 (leaf 5) (leaf 3))) (ask 12 (leaf 5) (ask 9 (leaf 5) (leaf 3))))

def part4_978 : Tree :=
  (ask 26 (ask 12 (leaf 5) (ask 9 (leaf 5) (leaf 3))) (leaf 5))

def part4_979 : Tree :=
  (ask 23 (ask 121 (leaf 7) (leaf 5)) (ask 5 (leaf 5) (leaf 2)))

def part4_980 : Tree :=
  (ask 17 (ask 27 (leaf 5) (ask 5 (leaf 5) (leaf 2))) (ask 5 (ask 9 (leaf 5) (leaf 2)) (leaf 2)))

def part4_981 : Tree :=
  (ask 27 (leaf 5) (ask 9 (leaf 5) (ask 1 (leaf 3) (leaf 2))))

def part4_982 : Tree :=
  (ask 37 (leaf 5) (ask 19 (leaf 5) (ask 5 (leaf 3) (leaf 2))))

def part4_983 : Tree :=
  (ask 191 (ask 16 (ask 156 (ask 128 part4_971 part4_972) (ask 121 part4_973 part4_974)) (ask 51 (ask 156 part4_975 part4_976) (ask 11 part4_977 part4_978))) (ask 16 (ask 156 (ask 51 part4_979 part4_980) (ask 26 part4_981 (leaf 5))) (ask 26 (ask 116 part4_982 (leaf 5)) (leaf 5))))

def part4_984 : Tree :=
  (ask 116 (ask 18 (ask 81 (leaf 7) (leaf 5)) (ask 15 (leaf 5) (leaf 3))) (leaf 5))

def part4_985 : Tree :=
  (ask 1 (ask 17 (leaf 5) (ask 5 (leaf 5) (leaf 3))) (leaf 5))

def part4_986 : Tree :=
  (ask 16 (ask 9 (leaf 5) (ask 5 (leaf 5) (leaf 2))) (leaf 5))

def part4_987 : Tree :=
  (ask 22 (leaf 5) (ask 52 (leaf 5) (ask 8 (leaf 3) (leaf 2))))

def part4_988 : Tree :=
  (ask 18 (ask 13 (leaf 5) (leaf 3)) (ask 25 (leaf 5) (ask 32 (leaf 5) (ask 39 (leaf 5) (leaf 7)))))

def part4_989 : Tree :=
  (ask 4 (ask 46 (ask 151 (ask 11 part4_984 part4_985) (ask 6 part4_986 (leaf 5))) (leaf 5)) (ask 172 (leaf 5) (ask 130 (leaf 5) (ask 137 part4_987 part4_988))))

def part4_990 : Tree :=
  (ask 13 (ask 27 (ask 76 (leaf 7) (leaf 5)) (leaf 5)) (ask 4 (leaf 5) (leaf 3)))

def part4_991 : Tree :=
  (ask 5 (leaf 5) (ask 35 (leaf 5) (leaf 3)))

def part4_992 : Tree :=
  (ask 4 (leaf 5) (ask 24 (leaf 5) (leaf 2)))

def part4_993 : Tree :=
  (ask 134 (leaf 5) (ask 6 (leaf 3) (leaf 2)))

def part4_994 : Tree :=
  (ask 44 (leaf 5) (ask 74 (leaf 5) (ask 6 (leaf 3) (leaf 2))))

def part4_995 : Tree :=
  (ask 4 (ask 34 (leaf 5) (leaf 2)) (leaf 2))

def part4_996 : Tree :=
  (ask 8 (ask 23 (leaf 5) (leaf 3)) (leaf 3))

def part4_997 : Tree :=
  (ask 27 (ask 32 (leaf 5) (ask 6 (leaf 3) (leaf 2))) (ask 34 (ask 29 (leaf 5) (leaf 3)) (ask 55 (leaf 5) (leaf 7))))

def part4_998 : Tree :=
  (ask 20 (ask 111 (ask 6 (ask 41 part4_990 part4_991) (ask 1 part4_992 (leaf 5))) (leaf 5)) (ask 104 (ask 44 (leaf 5) (ask 74 (leaf 5) part4_993)) (ask 209 (ask 24 part4_994 part4_995) (ask 48 part4_996 part4_997))))

def part4_999 : Tree :=
  (ask 45 (leaf 5) (leaf 3))

def part4_1000 : Tree :=
  (ask 35 (leaf 5) (ask 1 (leaf 3) (leaf 2)))

def part4_1001 : Tree :=
  (ask 37 (ask 12 (leaf 5) (leaf 3)) (ask 23 (leaf 5) (ask 44 (leaf 5) (ask 135 (leaf 5) (leaf 7)))))

def part4_1002 : Tree :=
  (ask 18 (leaf 5) (leaf 3))

def part4_1003 : Tree :=
  (ask 12 (leaf 5) (leaf 2))

def part4_1004 : Tree :=
  (ask 30 (leaf 5) (ask 44 (leaf 5) (ask 58 (leaf 5) (leaf 7))))

def part4_1005 : Tree :=
  (ask 72 (ask 17 (leaf 5) (leaf 3)) (ask 44 (leaf 5) (ask 135 (leaf 5) (leaf 7))))

def part4_1006 : Tree :=
  (ask 72 (leaf 5) (ask 79 (ask 24 (leaf 5) (leaf 3)) (ask 107 (leaf 5) (leaf 7))))

def part4_1007 : Tree :=
  (ask 107 (leaf 5) (leaf 7))

def part4_1008 : Tree :=
  (ask 79 (ask 114 (leaf 5) (leaf 7)) (leaf 7))

def part4_1009 : Tree :=
  (ask 44 (ask 79 (leaf 5) (ask 114 (leaf 5) (leaf 7))) (ask 58 (ask 93 (leaf 5) (leaf 7)) (ask 65 (ask 135 (leaf 5) (leaf 7)) (ask 72 part4_1007 part4_1008))))

def part4_1010 : Tree :=
  (ask 100 (ask 65 (ask 15 (leaf 5) (ask 30 (leaf 5) part4_999)) (ask 30 (ask 5 (leaf 5) part4_1000) (ask 16 (leaf 3) part4_1001))) (ask 23 (ask 128 (ask 3 (leaf 5) part4_1002) (ask 37 part4_1003 part4_1004)) (ask 30 (ask 65 (leaf 5) part4_1005) (ask 37 part4_1006 part4_1009))))

def part4_1011 : Tree :=
  (ask 56 (ask 91 (ask 168 (ask 3 part4_801 part4_822) (ask 133 part4_849 part4_860)) (ask 126 (ask 35 part4_882 part4_893) (ask 161 part4_907 part4_918))) (ask 196 (ask 91 (ask 63 part4_935 part4_948) (ask 126 part4_962 part4_970)) (ask 2 (ask 86 part4_983 part4_989) (ask 9 part4_998 part4_1010))))

def part4_1012 : Tree :=
  (ask 99 (leaf 7) (ask 134 (leaf 7) (leaf 5)))

def part4_1013 : Tree :=
  (ask 15 (ask 22 (ask 29 (leaf 7) (ask 64 (leaf 7) part4_1012)) (ask 42 (leaf 7) (ask 57 (leaf 7) part4_29))) (ask 35 (leaf 7) (ask 70 (leaf 7) (ask 50 (leaf 7) (leaf 5)))))

def part4_1014 : Tree :=
  (ask 58 (leaf 7) (ask 93 (leaf 7) (ask 128 (leaf 7) (leaf 5))))

def part4_1015 : Tree :=
  (ask 156 (leaf 7) (leaf 5))

def part4_1016 : Tree :=
  (ask 203 (leaf 7) (leaf 5))

def part4_1017 : Tree :=
  (ask 28 (ask 51 (ask 1 (ask 8 part4_1013 part4_1014) (leaf 7)) (ask 86 (leaf 7) (ask 121 (leaf 7) part4_1015))) (ask 98 (ask 58 (leaf 7) (ask 93 (leaf 7) part4_137)) (ask 133 (ask 168 (leaf 7) part4_1016) (ask 168 part4_1016 (leaf 5)))))

def part4_1018 : Tree :=
  (ask 65 (ask 58 (ask 35 (leaf 7) (ask 70 (leaf 7) part4_471)) (ask 93 (leaf 7) (ask 128 (leaf 7) (leaf 5)))) (ask 100 (ask 135 (leaf 7) (ask 170 (leaf 7) (leaf 5))) (ask 135 (ask 170 (leaf 7) (leaf 5)) (leaf 5))))

def part4_1019 : Tree :=
  (ask 28 (ask 30 (ask 51 (leaf 7) (ask 86 (leaf 7) part4_920)) (ask 65 (leaf 7) (ask 100 (leaf 7) (leaf 5)))) (ask 98 (leaf 7) (ask 133 (leaf 7) (leaf 5))))

def part4_1020 : Tree :=
  (ask 126 (ask 161 (leaf 7) (ask 196 (leaf 7) (leaf 5))) (ask 161 (ask 196 (leaf 7) (leaf 5)) (leaf 5)))

def part4_1021 : Tree :=
  (ask 5 (ask 19 (ask 26 (ask 33 (leaf 7) part4_37) (ask 61 (leaf 7) part4_10)) (ask 79 (leaf 7) (ask 54 (leaf 7) (leaf 5)))) (ask 30 (leaf 7) (ask 65 (leaf 7) (leaf 5))))

def part4_1022 : Tree :=
  (ask 119 (leaf 7) (ask 65 (ask 84 (leaf 7) (leaf 5)) (leaf 3)))

def part4_1023 : Tree :=
  (ask 114 (ask 184 (leaf 7) (leaf 5)) (leaf 5))

def part4_1024 : Tree :=
  (ask 12 (ask 19 (ask 26 (ask 33 (leaf 7) part4_37) (ask 61 (leaf 7) part4_10)) (ask 44 (leaf 7) (ask 54 (leaf 7) (leaf 5)))) (ask 72 (leaf 7) (ask 107 (leaf 7) (leaf 5))))

def part4_1025 : Tree :=
  (ask 58 (ask 72 (leaf 7) (leaf 5)) (leaf 3))

def part4_1026 : Tree :=
  (ask 177 (leaf 7) (leaf 5))

def part4_1027 : Tree :=
  (ask 37 (ask 44 (ask 21 (ask 30 part4_1017 part4_1018) (ask 91 part4_1019 part4_1020)) (ask 149 (ask 12 part4_1021 (leaf 7)) (ask 79 part4_1022 part4_1023))) (ask 142 (ask 30 (ask 5 part4_1024 (leaf 7)) (ask 65 (leaf 7) part4_63)) (ask 107 (ask 112 (leaf 7) part4_1025) (ask 72 part4_1026 (leaf 5)))))

def part4_1028 : Tree :=
  (ask 12 (ask 19 (ask 26 (ask 33 (leaf 7) part4_37) (ask 61 (leaf 7) part4_10)) (ask 44 (leaf 7) (ask 54 (leaf 7) (leaf 5)))) (ask 37 (leaf 7) (ask 72 (leaf 7) (leaf 5))))

def part4_1029 : Tree :=
  (ask 30 (ask 44 (leaf 7) (leaf 5)) (leaf 3))

def part4_1030 : Tree :=
  (ask 149 (leaf 7) (leaf 5))

def part4_1031 : Tree :=
  (ask 119 (ask 114 (ask 30 (ask 5 part4_1028 (leaf 7)) (ask 65 (leaf 7) part4_63)) (ask 154 (ask 84 (leaf 7) part4_1029) (ask 44 part4_55 (leaf 5)))) (ask 44 (ask 79 (ask 114 (leaf 7) part4_1030) (ask 114 part4_1030 (leaf 5))) (ask 79 (ask 114 part4_1030 (leaf 5)) (leaf 5))))

def part4_1032 : Tree :=
  (ask 11 (ask 18 (ask 25 (ask 32 (leaf 7) part4_494) (ask 60 (leaf 7) part4_495)) (ask 58 (leaf 7) (ask 53 (leaf 7) (leaf 5)))) (ask 51 (leaf 7) (ask 86 (leaf 7) (leaf 5))))

def part4_1033 : Tree :=
  (ask 203 (leaf 7) (ask 5 (leaf 5) (leaf 3)))

def part4_1034 : Tree :=
  (ask 35 (ask 154 (leaf 7) (leaf 5)) (leaf 3))

def part4_1035 : Tree :=
  (ask 154 (leaf 7) (leaf 5))

def part4_1036 : Tree :=
  (ask 44 (ask 128 (ask 9 (ask 4 part4_1032 (leaf 7)) (ask 79 (leaf 7) part4_54)) (ask 168 (ask 98 (leaf 7) part4_1033) (ask 58 part4_52 (leaf 5)))) (ask 98 (ask 84 (ask 119 (leaf 7) part4_1034) (ask 119 part4_1035 (leaf 5))) (ask 35 (ask 119 part4_207 part4_314) (leaf 3))))

def part4_1037 : Tree :=
  (ask 133 (ask 168 (ask 44 (ask 58 (leaf 7) part4_52) (ask 119 (leaf 7) part4_286)) (ask 58 (ask 93 (leaf 7) (leaf 5)) (leaf 5))) (ask 58 (ask 93 (ask 128 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5)))

def part4_1038 : Tree :=
  (ask 196 (leaf 7) (leaf 5))

def part4_1039 : Tree :=
  (ask 84 (ask 98 (ask 126 (leaf 7) (ask 161 (leaf 7) part4_1038)) (ask 133 (leaf 7) (ask 168 (leaf 7) (leaf 5)))) (ask 154 (leaf 7) (ask 1 (ask 29 (leaf 7) (leaf 5)) (leaf 7))))

def part4_1040 : Tree :=
  (ask 84 (leaf 7) (ask 1 (ask 29 (leaf 7) (leaf 5)) (leaf 7)))

def part4_1041 : Tree :=
  (ask 1 (ask 29 (leaf 7) (leaf 5)) (leaf 7))

def part4_1042 : Tree :=
  (ask 91 (ask 119 (ask 35 (ask 42 part4_1039 part4_100) (ask 70 (leaf 7) part4_471)) (ask 154 (ask 35 part4_1040 part4_275) (ask 84 part4_1041 (leaf 5)))) (ask 161 (ask 154 (ask 126 (leaf 7) part4_1038) (ask 196 part4_217 (leaf 3))) (ask 126 (ask 196 (leaf 7) (leaf 5)) (leaf 5))))

def part4_1043 : Tree :=
  (ask 133 (ask 154 (ask 91 (ask 98 (leaf 7) part4_461) (ask 126 (leaf 7) (leaf 5))) (ask 196 (ask 84 (leaf 7) (leaf 5)) (ask 8 (leaf 3) (leaf 2)))) (ask 98 (ask 91 (ask 154 part4_461 (leaf 3)) (leaf 3)) (ask 10 (leaf 5) (ask 1 (leaf 5) (leaf 3)))))

def part4_1044 : Tree :=
  (ask 161 (ask 28 (ask 84 (ask 91 (leaf 7) part4_1038) (ask 119 (leaf 7) (leaf 5))) (ask 133 (leaf 7) (ask 1 (leaf 5) (leaf 3)))) (ask 91 (ask 196 (leaf 7) (leaf 5)) (leaf 5)))

def part4_1045 : Tree :=
  (ask 91 (ask 161 (ask 196 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5))

def part4_1046 : Tree :=
  (ask 12 (ask 19 (ask 26 (ask 33 (leaf 7) part4_37) (ask 61 (leaf 7) part4_10)) (ask 64 (leaf 7) (ask 54 (leaf 7) (leaf 5)))) (ask 57 (leaf 7) (ask 92 (leaf 7) (leaf 5))))

def part4_1047 : Tree :=
  (ask 92 (leaf 7) (ask 127 (leaf 7) (leaf 5)))

def part4_1048 : Tree :=
  (ask 92 (ask 127 (leaf 7) (leaf 5)) (leaf 5))

def part4_1049 : Tree :=
  (ask 77 (leaf 7) (ask 44 (leaf 5) (leaf 3)))

def part4_1050 : Tree :=
  (ask 1 (ask 29 (ask 22 (ask 5 part4_1046 (leaf 7)) (ask 57 part4_1047 part4_1048)) (ask 154 (ask 92 part4_26 part4_1049) (ask 64 part4_53 (leaf 5)))) (ask 161 (ask 91 (ask 42 part4_574 part4_1) (ask 196 (leaf 7) part4_360)) (ask 21 (ask 91 (leaf 7) (leaf 5)) (leaf 5))))

def part4_1051 : Tree :=
  (ask 27 (ask 34 (ask 48 (leaf 7) (ask 83 (leaf 7) (leaf 5))) (ask 69 (leaf 7) (leaf 5))) (ask 62 (leaf 7) (leaf 5)))

def part4_1052 : Tree :=
  (ask 161 (leaf 7) (ask 17 (leaf 5) (leaf 3)))

def part4_1053 : Tree :=
  (ask 203 (leaf 7) (ask 11 (leaf 5) (leaf 3)))

def part4_1054 : Tree :=
  (ask 35 (leaf 7) (leaf 3))

def part4_1055 : Tree :=
  (ask 190 (ask 13 (ask 35 (ask 41 part4_1051 part4_1052) (ask 20 part4_476 (leaf 3))) (ask 28 (ask 98 (leaf 7) part4_1053) (ask 98 part4_207 (leaf 5)))) (ask 98 (leaf 7) (ask 1 (ask 28 part4_1054 part4_305) (leaf 7))))

def part4_1056 : Tree :=
  (ask 79 (ask 35 (ask 21 (ask 28 part4_255 part4_478) (ask 91 (leaf 7) (leaf 5))) (ask 77 (ask 70 (leaf 7) (leaf 5)) (leaf 3))) (leaf 7))

def part4_1057 : Tree :=
  (ask 84 (leaf 7) (ask 119 (leaf 7) (ask 154 (leaf 7) (ask 16 (leaf 5) (leaf 7)))))

def part4_1058 : Tree :=
  (ask 42 (ask 84 (leaf 7) (ask 119 (leaf 7) (leaf 5))) (ask 77 (leaf 7) (leaf 5)))

def part4_1059 : Tree :=
  (ask 112 (ask 35 (ask 98 (ask 21 part4_1058 part4_548) (ask 28 part4_275 part4_305)) (ask 77 (ask 98 (leaf 7) (leaf 3)) (leaf 3))) (ask 77 (ask 28 (ask 42 (leaf 7) part4_305) (leaf 2)) (ask 20 (leaf 5) (ask 8 (leaf 5) part4_310))))

def part4_1060 : Tree :=
  (ask 42 (ask 112 (ask 77 (leaf 7) (ask 8 (leaf 5) (leaf 3))) (leaf 5)) (ask 10 (leaf 5) (ask 20 (leaf 5) (ask 4 (leaf 5) (leaf 2)))))

def part4_1061 : Tree :=
  (ask 35 (ask 98 (ask 77 (leaf 7) (ask 9 part4_314 (leaf 7))) (ask 77 (ask 119 (leaf 7) (leaf 3)) (leaf 3))) (ask 77 (ask 98 (ask 119 (leaf 7) (leaf 3)) (leaf 3)) (leaf 3)))

def part4_1062 : Tree :=
  (ask 16 (ask 8 (leaf 5) (leaf 3)) (leaf 7))

def part4_1063 : Tree :=
  (ask 9 (ask 112 (ask 35 (ask 77 (leaf 7) part4_1062) (ask 77 part4_491 (leaf 3))) (ask 44 (leaf 5) (ask 98 part4_533 part4_623))) (ask 77 (leaf 7) (ask 16 (ask 30 part4_286 (leaf 7)) (leaf 7))))

def part4_1064 : Tree :=
  (ask 2 (ask 16 (ask 23 (ask 9 part4_1027 part4_1031) (ask 28 part4_1036 part4_1037)) (ask 21 (ask 28 part4_1042 part4_1043) (ask 126 part4_1044 part4_1045))) (ask 182 (ask 135 (ask 8 part4_1050 part4_1055) (ask 9 part4_1056 part4_1057)) (ask 65 (ask 147 part4_1059 part4_1060) (ask 142 part4_1061 part4_1063))))

def part4_1065 : Tree :=
  (ask 12 (ask 19 (ask 26 (ask 33 (leaf 7) part4_37) (ask 61 (leaf 7) part4_10)) (ask 39 (leaf 7) (ask 54 (leaf 7) (leaf 5)))) (ask 67 (leaf 7) (ask 102 (leaf 7) (leaf 5))))

def part4_1066 : Tree :=
  (ask 32 (ask 4 (ask 25 (ask 5 part4_1065 (leaf 7)) (ask 60 (leaf 7) part4_495)) (ask 39 (ask 74 (leaf 7) part4_450) (ask 74 part4_450 (leaf 5)))) (ask 42 (ask 74 (ask 67 (leaf 7) part4_439) (ask 119 (leaf 7) part4_391)) (ask 67 (ask 102 (leaf 7) (leaf 5)) (leaf 5))))

def part4_1067 : Tree :=
  (ask 98 (ask 42 (ask 28 (ask 119 (leaf 7) part4_1041) (ask 133 (leaf 7) (leaf 5))) (ask 147 (leaf 7) (ask 3 (leaf 5) (leaf 3)))) (ask 28 (ask 133 (leaf 7) (leaf 5)) (leaf 5)))

def part4_1068 : Tree :=
  (ask 26 (leaf 5) (leaf 3))

def part4_1069 : Tree :=
  (ask 21 (leaf 7) (leaf 5))

def part4_1070 : Tree :=
  (ask 17 (ask 21 (ask 38 (ask 24 part4_8 part4_364) (ask 98 (leaf 7) part4_1068)) (ask 31 (ask 66 (leaf 7) (leaf 5)) (leaf 5))) (ask 98 (ask 24 (ask 77 part4_1069 part4_538) (leaf 7)) (ask 35 (ask 77 (leaf 7) (leaf 3)) (leaf 3))))

def part4_1071 : Tree :=
  (ask 161 (leaf 7) (ask 18 (ask 39 (ask 2 (leaf 5) (leaf 3)) (leaf 7)) (leaf 7)))

def part4_1072 : Tree :=
  (ask 105 (ask 36 (ask 8 (ask 22 part4_26 part4_705) (ask 43 (leaf 7) (leaf 5))) (ask 21 (leaf 7) (ask 3 (leaf 5) (leaf 3)))) (ask 15 (ask 36 (leaf 7) (leaf 3)) (leaf 3)))

def part4_1073 : Tree :=
  (ask 36 (ask 2 (ask 9 (ask 44 (leaf 7) (leaf 5)) (leaf 5)) (ask 23 (leaf 5) (leaf 7))) (ask 8 (ask 92 (ask 3 (leaf 5) (leaf 3)) (leaf 7)) (leaf 7)))

def part4_1074 : Tree :=
  (ask 109 (ask 39 (ask 11 (leaf 7) (leaf 3)) (ask 3 (leaf 5) (leaf 3))) (leaf 5))

def part4_1075 : Tree :=
  (ask 25 (leaf 5) (ask 11 (leaf 5) (ask 18 (leaf 5) (leaf 7))))

def part4_1076 : Tree :=
  (ask 16 (ask 2 (ask 23 (ask 44 (leaf 7) part4_55) (ask 58 (leaf 7) (leaf 5))) (ask 37 (leaf 7) (leaf 5))) (ask 91 (leaf 7) (ask 4 (leaf 5) (leaf 3))))

def part4_1077 : Tree :=
  (ask 2 (ask 1 (ask 29 (ask 64 (leaf 7) (leaf 5)) (leaf 5)) (ask 8 (leaf 5) (leaf 7))) (ask 16 (ask 23 (leaf 5) (leaf 7)) (leaf 7)))

def part4_1078 : Tree :=
  (ask 9 (ask 44 (ask 79 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5))

def part4_1079 : Tree :=
  (ask 72 (leaf 5) (ask 16 (ask 3 (leaf 5) (leaf 3)) (ask 28 (leaf 7) (leaf 2))))

def part4_1080 : Tree :=
  (ask 19 (ask 54 (ask 89 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5))

def part4_1081 : Tree :=
  (ask 26 (leaf 5) (ask 40 (ask 2 (leaf 5) (leaf 3)) (leaf 7)))

def part4_1082 : Tree :=
  (ask 154 (ask 84 (ask 11 (ask 18 part4_1066 part4_1067) (ask 60 part4_1070 part4_1071)) (ask 119 (ask 29 part4_1072 part4_1073) (ask 4 part4_1074 part4_1075))) (ask 119 (ask 84 (ask 9 part4_1076 part4_1077) (ask 30 part4_1078 part4_1079)) (ask 84 (ask 5 part4_1080 part4_1081) (leaf 5))))

def part4_1083 : Tree :=
  (ask 80 (leaf 7) (leaf 5))

def part4_1084 : Tree :=
  (ask 161 (leaf 7) (ask 2 (leaf 5) (leaf 3)))

def part4_1085 : Tree :=
  (ask 136 (leaf 7) (leaf 5))

def part4_1086 : Tree :=
  (ask 24 (ask 101 (ask 10 (ask 5 part4_779 (leaf 7)) (ask 45 (leaf 7) part4_1083)) (ask 66 (ask 206 (leaf 7) part4_1084) (ask 31 part4_1085 (leaf 5)))) (ask 119 (ask 66 (ask 59 (leaf 7) part4_196) (ask 21 (leaf 7) part4_387)) (ask 59 (ask 94 (leaf 7) (leaf 5)) (leaf 5))))

def part4_1087 : Tree :=
  (ask 39 (leaf 7) (leaf 5))

def part4_1088 : Tree :=
  (ask 29 (leaf 5) (leaf 3))

def part4_1089 : Tree :=
  (ask 11 (ask 42 (ask 32 (ask 4 (leaf 7) part4_1087) (ask 77 (leaf 7) part4_1088)) (ask 32 (ask 67 (leaf 7) (leaf 5)) (leaf 5))) (ask 119 (ask 18 (ask 77 part4_1069 part4_604) (leaf 7)) (ask 35 (ask 77 (leaf 7) (leaf 3)) (leaf 3))))

def part4_1090 : Tree :=
  (ask 119 (leaf 7) (ask 154 (leaf 7) (leaf 5)))

def part4_1091 : Tree :=
  (ask 168 (ask 21 (ask 77 (ask 98 part4_1090 part4_1016) (ask 182 (leaf 7) part4_286)) (ask 147 (ask 91 (leaf 7) (leaf 5)) (ask 5 (leaf 3) (leaf 2)))) (ask 98 (ask 21 (ask 42 part4_1016 (leaf 3)) (leaf 3)) (ask 15 (leaf 5) (ask 6 (leaf 5) (leaf 3)))))

def part4_1092 : Tree :=
  (ask 168 (leaf 7) (ask 17 (ask 59 (ask 6 (leaf 5) (leaf 3)) (leaf 7)) (leaf 7)))

def part4_1093 : Tree :=
  (ask 1 (ask 8 (leaf 7) (leaf 5)) (leaf 7))

def part4_1094 : Tree :=
  (ask 21 (ask 42 (ask 119 (ask 168 (leaf 7) part4_1093) (ask 154 (leaf 7) (leaf 5))) (ask 77 (leaf 7) (leaf 5))) (ask 147 (ask 91 (leaf 7) (leaf 5)) (ask 1 (leaf 3) (leaf 2))))

def part4_1095 : Tree :=
  (ask 168 (ask 21 (ask 77 (ask 4 part4_102 (leaf 7)) (leaf 2)) (leaf 2)) (ask 5 (leaf 5) (ask 1 (leaf 5) (leaf 2))))

def part4_1096 : Tree :=
  (ask 203 (ask 1 (ask 8 (leaf 7) (leaf 5)) (leaf 7)) (ask 5 (leaf 5) (ask 11 (leaf 5) (ask 1 (leaf 3) (leaf 2)))))

def part4_1097 : Tree :=
  (ask 189 (leaf 7) (ask 1 (ask 29 (leaf 7) (leaf 5)) (leaf 7)))

def part4_1098 : Tree :=
  (ask 154 (ask 21 (ask 42 (ask 98 part4_1097 part4_207) (ask 77 (leaf 7) (leaf 5))) (ask 126 (leaf 7) (ask 3 (leaf 5) (leaf 3)))) (ask 189 (ask 1 (ask 29 (leaf 7) (leaf 5)) (leaf 7)) (leaf 5)))

def part4_1099 : Tree :=
  (ask 98 (ask 21 (ask 189 (ask 133 (leaf 7) (leaf 5)) (ask 12 (leaf 5) (leaf 3))) (leaf 3)) (ask 15 (leaf 5) (ask 6 (leaf 5) (leaf 3))))

def part4_1100 : Tree :=
  (ask 42 (ask 168 (ask 154 (leaf 7) (leaf 5)) (ask 15 (leaf 5) (leaf 3))) (leaf 3))

def part4_1101 : Tree :=
  (ask 189 (ask 77 (ask 1 (ask 29 (leaf 7) (leaf 5)) (leaf 7)) (leaf 3)) (ask 15 (leaf 5) (ask 19 (leaf 3) (ask 1 (leaf 5) (leaf 2)))))

def part4_1102 : Tree :=
  (ask 15 (ask 30 (leaf 5) (ask 6 (leaf 5) (leaf 3))) (ask 6 (ask 12 (leaf 5) (leaf 3)) (leaf 3)))

def part4_1103 : Tree :=
  (ask 15 (leaf 5) (ask 6 (leaf 5) (leaf 3)))

def part4_1104 : Tree :=
  (ask 84 (ask 133 (ask 3 (ask 17 part4_1086 part4_1089) (ask 10 part4_1091 part4_1092)) (ask 98 (ask 203 part4_1094 part4_1095) (ask 168 part4_1096 (leaf 5)))) (ask 119 (ask 105 (ask 168 part4_1098 part4_1099) (ask 21 part4_1100 (leaf 3))) (ask 154 (ask 168 part4_1101 part4_1102) (ask 4 part4_1103 (leaf 5)))))

def part4_1105 : Tree :=
  (ask 21 (ask 42 (ask 119 (ask 168 (leaf 7) part4_1093) (ask 154 (leaf 7) (leaf 5))) (ask 77 (leaf 7) (leaf 5))) (ask 126 (leaf 7) (ask 3 (leaf 5) (leaf 3))))

def part4_1106 : Tree :=
  (ask 168 (ask 91 (ask 2 (ask 23 (leaf 7) (leaf 5)) (leaf 7)) (leaf 3)) (leaf 5))

def part4_1107 : Tree :=
  (ask 21 (ask 168 (ask 119 (leaf 7) (leaf 5)) (ask 12 (leaf 5) (leaf 3))) (leaf 3))

def part4_1108 : Tree :=
  (ask 84 (ask 1 (ask 8 (leaf 7) (leaf 5)) (leaf 7)) (leaf 5))

def part4_1109 : Tree :=
  (ask 5 (leaf 5) (ask 1 (leaf 5) (leaf 2)))

def part4_1110 : Tree :=
  (ask 30 (leaf 5) (ask 6 (leaf 5) (ask 2 (leaf 3) (leaf 2))))

def part4_1111 : Tree :=
  (ask 5 (leaf 5) (ask 2 (leaf 5) (leaf 3)))

def part4_1112 : Tree :=
  (ask 98 (ask 203 (ask 84 (ask 133 part4_1105 part4_1106) (ask 154 part4_1107 part4_1103)) (ask 133 (ask 168 part4_1108 part4_1103) (ask 8 part4_1109 (leaf 5)))) (ask 133 (ask 203 (ask 168 part4_1108 part4_1110) (ask 13 part4_1111 (leaf 5))) (leaf 5)))

def part4_1113 : Tree :=
  (ask 12 (ask 19 (ask 26 (ask 33 (leaf 7) part4_37) (ask 61 (leaf 7) part4_10)) (ask 64 (leaf 7) (ask 54 (leaf 7) (leaf 5)))) (ask 22 (leaf 7) (ask 57 (leaf 7) (leaf 5))))

def part4_1114 : Tree :=
  (ask 85 (leaf 7) (leaf 5))

def part4_1115 : Tree :=
  (ask 8 (ask 29 (ask 15 (ask 5 part4_1113 (leaf 7)) (ask 50 (leaf 7) part4_1114)) (ask 84 (ask 154 (leaf 7) part4_682) (ask 64 part4_53 (leaf 5)))) (ask 28 (ask 203 (ask 84 (leaf 7) part4_1035) (ask 35 part4_462 (leaf 3))) (ask 63 (ask 133 (leaf 7) (leaf 5)) (leaf 5))))

def part4_1116 : Tree :=
  (ask 91 (leaf 7) (ask 196 (leaf 7) (leaf 5)))

def part4_1117 : Tree :=
  (ask 50 (ask 161 (ask 28 (ask 84 part4_1116 part4_1035) (ask 133 (leaf 7) part4_360)) (ask 91 (ask 196 (leaf 7) (leaf 5)) (leaf 5))) (ask 91 (leaf 7) (ask 161 (leaf 7) (ask 196 (leaf 7) (leaf 5)))))

def part4_1118 : Tree :=
  (ask 161 (ask 63 (ask 84 (ask 196 (leaf 7) part4_794) (ask 154 (leaf 7) (leaf 5))) (ask 168 (leaf 7) (ask 6 (leaf 5) (leaf 3)))) (ask 196 (ask 3 (ask 31 (leaf 7) (leaf 5)) (leaf 7)) (leaf 5)))

def part4_1119 : Tree :=
  (ask 161 (ask 196 (ask 3 (ask 31 (leaf 7) (leaf 5)) (leaf 7)) (leaf 5)) (leaf 5))

def part4_1120 : Tree :=
  (ask 154 (ask 203 (ask 21 (ask 189 (leaf 7) part4_1041) (ask 91 (leaf 7) (leaf 5))) (ask 35 (ask 28 (leaf 7) (leaf 5)) (leaf 3))) (ask 189 (ask 1 (ask 29 (leaf 7) (leaf 5)) (leaf 7)) (leaf 5)))

def part4_1121 : Tree :=
  (ask 91 (ask 203 (ask 21 (ask 35 part4_1035 (leaf 3)) (leaf 5)) (leaf 3)) (ask 5 (leaf 5) (ask 23 (leaf 5) (ask 1 (leaf 3) (leaf 2)))))

def part4_1122 : Tree :=
  (ask 154 (ask 161 (ask 1 (ask 29 (leaf 7) (leaf 5)) (leaf 7)) (ask 8 (leaf 5) (leaf 3))) (leaf 5))

def part4_1123 : Tree :=
  (ask 133 (leaf 7) (ask 168 (leaf 7) (leaf 5)))

def part4_1124 : Tree :=
  (ask 161 (ask 63 (ask 21 (ask 84 part4_1123 part4_1035) (ask 91 (leaf 7) (leaf 5))) (ask 133 (ask 168 (leaf 7) (leaf 5)) (leaf 5))) (ask 21 (ask 203 (ask 91 (leaf 7) (leaf 5)) (ask 29 (leaf 5) (leaf 3))) (leaf 5)))

def part4_1125 : Tree :=
  (ask 84 (ask 77 (ask 161 (ask 63 part4_1035 (leaf 5)) (ask 2 (leaf 5) (leaf 3))) (leaf 3)) (ask 2 (leaf 5) (ask 17 (leaf 5) (leaf 3))))

def part4_1126 : Tree :=
  (ask 119 (ask 161 (ask 63 (leaf 7) (leaf 5)) (ask 5 (leaf 5) (leaf 3))) (ask 5 (ask 20 (leaf 5) (leaf 3)) (leaf 3)))

def part4_1127 : Tree :=
  (ask 35 (ask 119 (ask 21 (ask 133 (leaf 7) (leaf 5)) (leaf 5)) (ask 2 (leaf 5) (leaf 3))) (leaf 3))

def part4_1128 : Tree :=
  (ask 2 (leaf 5) (ask 32 (leaf 5) (ask 4 (leaf 3) (leaf 2))))

def part4_1129 : Tree :=
  (ask 2 (leaf 5) (ask 17 (leaf 5) (leaf 3)))

def part4_1130 : Tree :=
  (ask 98 (ask 119 (ask 21 (ask 1 part4_1115 part4_1117) (ask 91 part4_1118 part4_1119)) (ask 84 (ask 161 part4_1120 part4_1121) (ask 189 part4_1122 (leaf 5)))) (ask 28 (ask 35 (ask 119 part4_1124 part4_1125) (ask 77 part4_1126 (leaf 3))) (ask 63 (ask 168 part4_1127 part4_1128) (ask 3 part4_1129 (leaf 5)))))

def part4_1131 : Tree :=
  (ask 42 (leaf 7) (ask 112 (leaf 7) (leaf 5)))

def part4_1132 : Tree :=
  (ask 91 (ask 119 (ask 21 (ask 28 part4_1131 part4_462) (ask 161 (leaf 7) (leaf 5))) (ask 161 (ask 154 (leaf 7) (leaf 5)) (leaf 3))) (ask 21 (ask 161 (leaf 7) (leaf 5)) (leaf 5)))

def part4_1133 : Tree :=
  (ask 119 (ask 154 (ask 21 (leaf 7) (leaf 5)) (ask 2 (leaf 5) (leaf 2))) (leaf 5))

def part4_1134 : Tree :=
  (ask 119 (ask 168 (ask 161 (leaf 7) (ask 2 (leaf 5) (leaf 3))) (ask 2 (leaf 5) (leaf 2))) (ask 2 (ask 17 (leaf 5) (leaf 3)) (leaf 3)))

def part4_1135 : Tree :=
  (ask 10 (ask 20 (leaf 5) (ask 2 (leaf 5) (ask 4 (leaf 3) (leaf 2)))) (ask 2 (ask 12 (leaf 5) (leaf 2)) (leaf 2)))

def part4_1136 : Tree :=
  (ask 2 (ask 12 (ask 9 (ask 21 part4_6 (leaf 5)) (leaf 5)) (leaf 5)) (ask 20 (leaf 5) (ask 50 (leaf 5) (ask 4 (leaf 3) (leaf 2)))))

def part4_1137 : Tree :=
  (ask 110 (ask 47 (leaf 7) (ask 20 (leaf 5) (leaf 3))) (leaf 3))

def part4_1138 : Tree :=
  (ask 82 (leaf 3) (ask 40 (ask 20 (leaf 5) (leaf 3)) (leaf 7)))

def part4_1139 : Tree :=
  (ask 28 (ask 98 (leaf 7) (leaf 3)) (ask 2 (leaf 5) (leaf 2)))

def part4_1140 : Tree :=
  (ask 2 (ask 5 (leaf 5) (leaf 3)) (leaf 3))

def part4_1141 : Tree :=
  (ask 5 (ask 17 (leaf 5) (leaf 3)) (leaf 3))

def part4_1142 : Tree :=
  (ask 50 (ask 65 (leaf 5) (leaf 3)) (leaf 3))

def part4_1143 : Tree :=
  (ask 35 (ask 77 (ask 98 (ask 84 part4_1132 part4_1133) (ask 28 part4_1134 part4_1135)) (ask 5 (ask 65 part4_1136 part4_1137) (ask 12 (leaf 3) part4_1138))) (ask 77 (ask 119 (ask 161 part4_1139 part4_1140) (ask 2 part4_1141 (leaf 3))) (ask 5 (ask 20 part4_1142 (leaf 3)) (leaf 3))))

def part4_1144 : Tree :=
  (ask 91 (ask 119 (ask 28 (ask 161 (leaf 7) part4_794) (ask 63 (leaf 7) (leaf 5))) (ask 161 (ask 154 (leaf 7) (leaf 5)) (leaf 3))) (ask 161 (ask 3 (ask 31 (leaf 7) (leaf 5)) (leaf 7)) (leaf 5)))

def part4_1145 : Tree :=
  (ask 119 (ask 189 (ask 91 (leaf 7) (leaf 5)) (ask 3 (leaf 5) (leaf 3))) (leaf 5))

def part4_1146 : Tree :=
  (ask 35 (ask 119 (ask 28 (ask 91 (leaf 7) (leaf 5)) (leaf 5)) (ask 2 (leaf 5) (leaf 3))) (leaf 3))

def part4_1147 : Tree :=
  (ask 42 (ask 98 (ask 84 (ask 91 (leaf 7) (leaf 5)) (leaf 5)) (ask 2 (leaf 5) (ask 6 (leaf 3) (leaf 2)))) (leaf 2))

def part4_1148 : Tree :=
  (ask 22 (leaf 3) (ask 20 (leaf 5) (ask 6 (leaf 3) (leaf 2))))

def part4_1149 : Tree :=
  (ask 10 (leaf 3) (ask 6 (leaf 3) (leaf 2)))

def part4_1150 : Tree :=
  (ask 61 (ask 63 (ask 26 (ask 9 (leaf 7) (leaf 5)) (ask 2 (leaf 5) (leaf 3))) (ask 12 (leaf 5) (leaf 3))) (leaf 5))

def part4_1151 : Tree :=
  (ask 77 (ask 51 (ask 35 (leaf 7) (leaf 3)) (ask 2 (leaf 5) (leaf 3))) (leaf 3))

def part4_1152 : Tree :=
  (ask 12 (ask 5 (leaf 5) (leaf 3)) (leaf 3))

def part4_1153 : Tree :=
  (ask 30 (leaf 5) (ask 12 (leaf 5) (ask 4 (leaf 3) (leaf 2))))

def part4_1154 : Tree :=
  (ask 35 (ask 161 (leaf 7) (ask 2 (leaf 5) (leaf 3))) (leaf 3))

def part4_1155 : Tree :=
  (ask 21 (ask 182 (ask 98 (ask 84 part4_1144 part4_1145) (ask 168 part4_1146 part4_1128)) (ask 35 (ask 77 part4_1147 part4_1148) (ask 4 (leaf 3) part4_1149))) (ask 16 (ask 30 (ask 5 part4_1150 part4_1151) (ask 1 (leaf 3) part4_1152)) (ask 91 (ask 65 part4_1153 part4_1154) (ask 1 part4_1111 (leaf 5)))))

def part4_1156 : Tree :=
  (ask 30 (ask 16 (ask 9 (ask 23 (leaf 7) (leaf 5)) (leaf 5)) (ask 12 (leaf 5) (leaf 2))) (leaf 2))

def part4_1157 : Tree :=
  (ask 20 (leaf 5) (ask 50 (leaf 5) (ask 6 (leaf 3) (leaf 2))))

def part4_1158 : Tree :=
  (ask 12 (leaf 5) (ask 42 (leaf 5) (ask 4 (leaf 3) (leaf 2))))

def part4_1159 : Tree :=
  (ask 10 (leaf 5) (ask 20 (leaf 5) (leaf 2)))

def part4_1160 : Tree :=
  (ask 20 (leaf 5) (ask 50 (leaf 5) (ask 4 (leaf 3) (leaf 2))))

def part4_1161 : Tree :=
  (ask 60 (ask 46 (leaf 7) (ask 10 (leaf 5) (leaf 2))) (leaf 2))

def part4_1162 : Tree :=
  (ask 20 (ask 30 (leaf 5) (leaf 2)) (leaf 2))

def part4_1163 : Tree :=
  (ask 50 (leaf 5) (ask 80 (leaf 5) (ask 4 (leaf 3) (leaf 2))))

def part4_1164 : Tree :=
  (ask 4 (ask 16 (leaf 3) (ask 20 (leaf 5) (ask 10 (leaf 3) (leaf 2)))) (ask 10 (ask 20 (leaf 5) (ask 16 (leaf 3) (leaf 2))) (leaf 2)))

def part4_1165 : Tree :=
  (ask 30 (leaf 5) (leaf 7))

def part4_1166 : Tree :=
  (ask 135 (ask 20 (leaf 5) (ask 50 (leaf 5) (ask 6 (leaf 3) (leaf 2)))) (ask 37 (ask 17 (leaf 5) (leaf 3)) (ask 9 (leaf 5) (ask 23 (leaf 5) part4_1165))))

def part4_1167 : Tree :=
  (ask 2 (ask 121 (ask 51 (ask 191 part4_1156 part4_1157) (ask 1 part4_1158 (leaf 5))) (ask 1 (ask 11 part4_1159 (leaf 5)) (leaf 5))) (ask 11 (ask 130 (ask 100 part4_1160 part4_1161) (ask 10 part4_1162 (leaf 2))) (ask 170 (ask 20 (leaf 5) part4_1163) (ask 121 part4_1164 part4_1166))))

def part4_1168 : Tree :=
  (ask 9 (ask 16 (ask 23 (ask 30 (leaf 7) part4_49) (ask 58 (leaf 7) part4_52)) (ask 36 (leaf 7) (ask 51 (leaf 7) (leaf 5)))) (ask 64 (leaf 7) (ask 99 (leaf 7) (leaf 5))))

def part4_1169 : Tree :=
  (ask 15 (ask 8 (ask 29 (ask 2 part4_1168 (leaf 7)) (ask 64 part4_1012 part4_253)) (ask 28 (ask 29 part4_41 part4_454) (ask 43 part4_203 (leaf 5)))) (ask 70 (ask 63 (ask 105 part4_1090 part4_535) (ask 168 (leaf 7) part4_387)) (ask 105 (ask 175 (leaf 7) (leaf 5)) (leaf 5))))

def part4_1170 : Tree :=
  (ask 91 (ask 119 (leaf 7) (ask 154 (leaf 7) (leaf 5))) (ask 126 (leaf 7) (leaf 5)))

def part4_1171 : Tree :=
  (ask 57 (ask 21 (ask 28 (ask 70 part4_1170 part4_471) (ask 133 (leaf 7) part4_360)) (ask 91 (ask 126 (leaf 7) (leaf 5)) (leaf 5))) (ask 21 (leaf 7) (ask 91 (leaf 7) (ask 126 (leaf 7) (leaf 5)))))

def part4_1172 : Tree :=
  (ask 175 (leaf 7) (ask 1 (ask 15 (leaf 7) (leaf 5)) (leaf 7)))

def part4_1173 : Tree :=
  (ask 105 (ask 119 (ask 21 (ask 28 part4_1172 part4_462) (ask 91 (leaf 7) (leaf 5))) (ask 161 (ask 154 (leaf 7) (leaf 5)) (leaf 3))) (ask 175 (ask 1 (ask 15 (leaf 7) (leaf 5)) (leaf 7)) (leaf 5)))

def part4_1174 : Tree :=
  (ask 105 (ask 175 (ask 1 (ask 15 (leaf 7) (leaf 5)) (leaf 7)) (leaf 5)) (leaf 5))

def part4_1175 : Tree :=
  (ask 133 (ask 2 (ask 9 (ask 16 part4_620 part4_592) (ask 119 (leaf 7) (leaf 5))) (ask 9 (ask 28 part4_544 (leaf 2)) (leaf 7))) (ask 28 (ask 168 (leaf 7) (leaf 5)) (leaf 5)))

def part4_1176 : Tree :=
  (ask 70 (ask 119 (ask 203 (ask 105 (leaf 7) (leaf 5)) (ask 11 (leaf 5) (leaf 3))) (leaf 3)) (ask 2 (leaf 5) (ask 11 (leaf 5) (leaf 3))))

def part4_1177 : Tree :=
  (ask 28 (ask 35 (ask 133 (leaf 7) (leaf 5)) (ask 11 (leaf 5) (leaf 3))) (leaf 5))

def part4_1178 : Tree :=
  (ask 119 (ask 21 (ask 28 (ask 70 part4_1097 part4_471) (ask 63 (leaf 7) (leaf 5))) (ask 126 (leaf 7) (ask 3 (leaf 5) (leaf 3)))) (ask 189 (ask 1 (ask 29 (leaf 7) (leaf 5)) (leaf 7)) (leaf 5)))

def part4_1179 : Tree :=
  (ask 105 (ask 119 (ask 70 (leaf 7) (leaf 5)) (ask 8 (leaf 5) (leaf 3))) (leaf 5))

def part4_1180 : Tree :=
  (ask 21 (ask 63 (ask 35 (ask 119 (leaf 7) (leaf 5)) (leaf 5)) (ask 6 (leaf 5) (leaf 3))) (leaf 3))

def part4_1181 : Tree :=
  (ask 12 (leaf 5) (ask 6 (leaf 5) (ask 4 (leaf 3) (leaf 2))))

def part4_1182 : Tree :=
  (ask 126 (ask 28 (ask 35 (ask 3 part4_50 (leaf 7)) (leaf 5)) (ask 6 (leaf 5) (leaf 2))) (leaf 2))

def part4_1183 : Tree :=
  (ask 12 (leaf 5) (ask 6 (leaf 5) (leaf 2)))

def part4_1184 : Tree :=
  (ask 84 (ask 98 (ask 35 (ask 1 part4_1169 part4_1171) (ask 70 part4_1173 part4_1174)) (ask 63 (ask 35 part4_1175 part4_1176) (ask 168 part4_1177 (leaf 5)))) (ask 154 (ask 168 (ask 35 part4_1178 part4_1179) (ask 98 part4_1180 part4_1181)) (ask 119 (ask 189 part4_1182 part4_1181) (ask 2 (leaf 5) part4_1183))))

def part4_1185 : Tree :=
  (ask 91 (ask 119 (ask 21 (ask 28 part4_481 part4_462) (ask 161 (leaf 7) (leaf 5))) (ask 161 (ask 154 (leaf 7) (leaf 5)) (leaf 3))) (ask 21 (ask 161 (leaf 7) (leaf 5)) (leaf 5)))

def part4_1186 : Tree :=
  (ask 119 (ask 154 (ask 21 (leaf 7) (leaf 5)) (ask 8 (leaf 5) (leaf 2))) (leaf 5))

def part4_1187 : Tree :=
  (ask 119 (ask 168 (ask 161 (leaf 7) (ask 5 (leaf 5) (leaf 3))) (ask 4 (leaf 5) (leaf 2))) (ask 5 (ask 20 (leaf 5) (leaf 3)) (leaf 3)))

def part4_1188 : Tree :=
  (ask 22 (ask 2 (leaf 5) (ask 20 (leaf 5) (ask 4 (leaf 3) (leaf 2)))) (ask 10 (ask 2 (leaf 5) (leaf 2)) (leaf 2)))

def part4_1189 : Tree :=
  (ask 80 (ask 5 (ask 3 (ask 19 part4_1069 (leaf 5)) (leaf 5)) (leaf 5)) (ask 2 (leaf 5) (ask 32 (leaf 5) (ask 4 (leaf 3) (leaf 2)))))

def part4_1190 : Tree :=
  (ask 122 (ask 80 (leaf 7) (ask 2 (leaf 5) (leaf 3))) (leaf 3))

def part4_1191 : Tree :=
  (ask 45 (leaf 3) (ask 52 (ask 2 (leaf 5) (leaf 3)) (leaf 7)))

def part4_1192 : Tree :=
  (ask 36 (ask 35 (ask 21 (ask 28 part4_176 (leaf 5)) (leaf 5)) (ask 2 (leaf 5) (leaf 3))) (ask 12 (leaf 5) (ask 42 (leaf 5) (ask 4 (leaf 3) (leaf 2)))))

def part4_1193 : Tree :=
  (ask 4 (ask 16 (leaf 3) (ask 44 (leaf 5) (ask 10 (leaf 3) (leaf 2)))) (ask 52 (ask 2 (leaf 5) (ask 10 (leaf 3) (leaf 2))) (leaf 2)))

def part4_1194 : Tree :=
  (ask 32 (leaf 5) (ask 62 (leaf 5) (ask 4 (leaf 3) (leaf 2))))

def part4_1195 : Tree :=
  (ask 42 (ask 196 (leaf 7) (ask 2 (leaf 5) (leaf 2))) (leaf 2))

def part4_1196 : Tree :=
  (ask 12 (ask 32 (leaf 5) (leaf 2)) (leaf 2))

def part4_1197 : Tree :=
  (ask 126 (ask 35 (ask 98 (ask 84 part4_1185 part4_1186) (ask 28 part4_1187 part4_1188)) (ask 17 (ask 47 part4_1189 part4_1190) (ask 10 (leaf 3) part4_1191))) (ask 22 (ask 1 (ask 92 part4_1192 part4_1193) (ask 2 (leaf 5) part4_1194)) (ask 112 (ask 161 part4_1195 part4_1128) (ask 2 part4_1196 (leaf 2)))))

def part4_1198 : Tree :=
  (ask 26 (ask 33 (ask 16 (ask 23 (leaf 7) part4_817) (ask 21 (leaf 7) (leaf 5))) (ask 23 (ask 28 (leaf 7) (leaf 5)) (leaf 5))) (ask 21 (ask 86 (ask 23 (leaf 7) (leaf 5)) (ask 2 (leaf 5) part4_310)) (leaf 5)))

def part4_1199 : Tree :=
  (ask 30 (ask 47 (ask 56 (ask 28 part4_217 (leaf 5)) (ask 2 (leaf 5) part4_310)) (leaf 3)) (ask 54 (ask 26 (leaf 7) (ask 56 (leaf 7) part4_623)) (ask 28 (ask 42 (leaf 7) (leaf 2)) (leaf 2))))

end TetraStereo.Combinatorics.Universal.Recover.Adaptive
