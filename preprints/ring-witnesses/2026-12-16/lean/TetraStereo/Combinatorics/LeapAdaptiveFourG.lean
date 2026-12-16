import TetraStereo.Combinatorics.LeapAdaptiveFourF

/-! # Subtrees for the four-error query strategy, part 7 -/
namespace TetraStereo.Combinatorics.Universal.Recover.Adaptive
open Tree

def part4_3600 : Tree :=
  (ask 70 (leaf 2) (ask 119 (ask 4 (leaf 5) (leaf 3)) (ask 28 (ask 3 (leaf 5) (leaf 2)) (ask 21 (leaf 5) (leaf 7)))))

def part4_3601 : Tree :=
  (ask 84 (leaf 5) (ask 161 (ask 6 (leaf 5) (leaf 3)) (ask 154 (leaf 5) (leaf 7))))

def part4_3602 : Tree :=
  (ask 154 (leaf 5) (leaf 7))

def part4_3603 : Tree :=
  (ask 91 (ask 161 (leaf 5) (leaf 7)) (leaf 7))

def part4_3604 : Tree :=
  (ask 21 (ask 91 (leaf 5) (ask 161 (leaf 5) (leaf 7))) (ask 28 (ask 168 (ask 3 (leaf 5) (leaf 2)) (leaf 7)) (ask 42 (ask 112 (leaf 5) (leaf 7)) (ask 84 part4_3602 part4_3603))))

def part4_3605 : Tree :=
  (ask 35 (ask 77 (ask 5 (leaf 3) (ask 20 (leaf 3) part4_3592)) (ask 119 (ask 2 (leaf 3) part4_3593) (ask 161 part4_3594 part4_3595))) (ask 77 (ask 5 (ask 12 part4_3596 (leaf 3)) (ask 65 part4_3597 part4_3598)) (ask 98 (ask 203 part4_3599 part4_3600) (ask 119 part4_3601 part4_3604))))

def part4_3606 : Tree :=
  (ask 3 (leaf 5) (ask 33 (leaf 5) (ask 5 (leaf 3) (leaf 2))))

def part4_3607 : Tree :=
  (ask 35 (leaf 3) (ask 119 (ask 9 (leaf 5) (leaf 3)) (ask 21 (leaf 5) (ask 133 (leaf 5) (leaf 7)))))

def part4_3608 : Tree :=
  (ask 119 (ask 4 (ask 9 (leaf 5) (leaf 3)) (leaf 3)) (ask 161 (ask 1 (leaf 5) (leaf 3)) (ask 63 (leaf 5) (leaf 7))))

def part4_3609 : Tree :=
  (ask 84 (leaf 5) (leaf 7))

def part4_3610 : Tree :=
  (ask 154 (ask 4 (leaf 5) (ask 19 (leaf 5) (leaf 3))) (ask 77 (leaf 3) (ask 161 (ask 1 (leaf 5) (leaf 3)) (ask 63 (leaf 5) part4_3609))))

def part4_3611 : Tree :=
  (ask 133 (ask 168 (leaf 5) (leaf 7)) (leaf 7))

def part4_3612 : Tree :=
  (ask 161 (ask 91 (leaf 5) (ask 203 (ask 13 (leaf 5) (leaf 3)) (ask 21 (leaf 5) (leaf 7)))) (ask 63 (ask 133 (leaf 5) (ask 168 (leaf 5) (leaf 7))) (ask 21 (ask 91 (leaf 5) (leaf 7)) (ask 84 part4_3602 part4_3611))))

def part4_3613 : Tree :=
  (ask 189 (leaf 5) (ask 161 (ask 1 (leaf 5) (leaf 3)) (ask 2 (leaf 7) (ask 9 (leaf 5) (leaf 7)))))

def part4_3614 : Tree :=
  (ask 77 (leaf 3) (leaf 7))

def part4_3615 : Tree :=
  (ask 21 (ask 6 (leaf 5) (ask 36 (leaf 5) (ask 2 (leaf 3) (leaf 2)))) (ask 35 (leaf 3) (ask 189 (leaf 5) (ask 91 (leaf 5) part4_3614))))

def part4_3616 : Tree :=
  (ask 1 (leaf 7) (ask 29 (leaf 5) (leaf 7)))

def part4_3617 : Tree :=
  (ask 189 (ask 154 (leaf 5) (ask 2 (leaf 7) (ask 9 (leaf 5) (leaf 7)))) (ask 203 (ask 63 (leaf 5) (ask 35 (leaf 3) (leaf 7))) (ask 21 (ask 91 (leaf 5) (leaf 7)) (ask 154 part4_3616 (leaf 7)))))

def part4_3618 : Tree :=
  (ask 161 (leaf 5) (ask 196 (leaf 5) (ask 2 (leaf 7) (ask 16 (leaf 5) (leaf 7)))))

def part4_3619 : Tree :=
  (ask 196 (ask 161 (leaf 5) (ask 2 (leaf 7) (ask 16 (leaf 5) (leaf 7)))) (ask 63 (ask 168 (ask 13 (leaf 5) (leaf 3)) (leaf 7)) (ask 84 (ask 154 (leaf 5) (leaf 7)) (ask 161 part4_3098 (leaf 7)))))

def part4_3620 : Tree :=
  (ask 91 (ask 196 (leaf 5) (leaf 7)) (leaf 7))

def part4_3621 : Tree :=
  (ask 15 (ask 91 (ask 22 (leaf 7) (ask 57 (leaf 7) (leaf 5))) (leaf 7)) (ask 161 (ask 91 (leaf 5) (ask 196 (leaf 5) (leaf 7))) (ask 28 (ask 133 part4_220 (leaf 7)) (ask 84 part4_3602 part4_3620))))

def part4_3622 : Tree :=
  (ask 35 (leaf 3) (leaf 7))

def part4_3623 : Tree :=
  (ask 189 (leaf 5) (leaf 7))

def part4_3624 : Tree :=
  (ask 161 (ask 196 (leaf 5) (leaf 7)) (leaf 7))

def part4_3625 : Tree :=
  (ask 10 (ask 35 (ask 70 (leaf 5) (leaf 7)) (leaf 7)) (ask 17 (ask 42 (ask 77 (leaf 5) (leaf 7)) (leaf 7)) (ask 84 (ask 154 part4_3623 (leaf 7)) (ask 91 part4_3624 (leaf 7)))))

def part4_3626 : Tree :=
  (ask 8 (ask 28 (ask 63 (leaf 5) (ask 133 (leaf 5) (leaf 7))) (ask 203 (ask 133 (leaf 5) part4_3622) (ask 84 part4_3602 (leaf 7)))) (ask 29 (ask 84 (ask 154 (leaf 5) part4_3623) (ask 154 part4_3623 (leaf 7))) (ask 28 (ask 63 part4_3562 (leaf 7)) (ask 3 (leaf 7) part4_3625))))

def part4_3627 : Tree :=
  (ask 98 (ask 28 (ask 63 (ask 3 (leaf 5) part4_3421) (ask 168 part4_3606 part4_3607)) (ask 35 (ask 77 (leaf 3) part4_3608) (ask 119 part4_3610 part4_3612))) (ask 119 (ask 84 (ask 154 (leaf 5) part4_3613) (ask 161 part4_3615 part4_3617)) (ask 21 (ask 91 part4_3618 part4_3619) (ask 1 part4_3621 part4_3626))))

def part4_3628 : Tree :=
  (ask 43 (leaf 5) (ask 58 (leaf 5) (leaf 3)))

def part4_3629 : Tree :=
  (ask 84 (leaf 5) (ask 5 (leaf 7) (ask 33 (leaf 5) (leaf 7))))

def part4_3630 : Tree :=
  (ask 23 (leaf 5) (ask 38 (leaf 5) (leaf 3)))

def part4_3631 : Tree :=
  (ask 105 (leaf 3) (ask 168 (ask 8 (leaf 5) (leaf 3)) (ask 119 (leaf 5) (leaf 7))))

def part4_3632 : Tree :=
  (ask 168 (leaf 5) (ask 70 (leaf 3) (ask 5 (leaf 7) (ask 33 (leaf 5) (leaf 7)))))

def part4_3633 : Tree :=
  (ask 1 (leaf 7) (ask 8 (leaf 5) (leaf 7)))

def part4_3634 : Tree :=
  (ask 21 (ask 126 (ask 11 (leaf 5) (leaf 3)) (leaf 7)) (ask 42 (ask 77 (leaf 5) (leaf 7)) (ask 119 (ask 154 (leaf 5) (leaf 7)) (ask 168 part4_3633 (leaf 7)))))

def part4_3635 : Tree :=
  (ask 98 (ask 133 (leaf 5) (ask 203 (ask 13 (leaf 5) part4_3628) (ask 168 part4_3545 part4_3629))) (ask 203 (ask 168 (ask 8 (leaf 5) part4_3630) (ask 133 part4_2622 part4_3629)) (ask 84 (ask 154 part4_272 part4_3631) (ask 133 part4_3632 part4_3634))))

def part4_3636 : Tree :=
  (ask 15 (ask 4 (ask 13 (leaf 5) (leaf 3)) (leaf 3)) (ask 30 (ask 4 (leaf 5) (leaf 3)) (leaf 5)))

def part4_3637 : Tree :=
  (ask 189 (ask 4 (leaf 5) (ask 30 (leaf 3) (ask 24 (leaf 5) (leaf 2)))) (ask 35 (leaf 3) (ask 5 (leaf 7) (ask 19 (leaf 5) (leaf 7)))))

def part4_3638 : Tree :=
  (ask 126 (leaf 3) (ask 168 (ask 13 (leaf 5) (leaf 3)) (ask 154 (leaf 5) (leaf 7))))

def part4_3639 : Tree :=
  (ask 133 (ask 8 (leaf 5) (ask 23 (leaf 5) (leaf 3))) (ask 21 (leaf 3) (ask 189 (ask 4 (leaf 5) (leaf 3)) (ask 98 (leaf 5) (leaf 7)))))

def part4_3640 : Tree :=
  (ask 189 (ask 5 (leaf 7) (ask 19 (leaf 5) (leaf 7))) (leaf 7))

def part4_3641 : Tree :=
  (ask 154 (ask 189 (leaf 5) (ask 5 (leaf 7) (ask 19 (leaf 5) (leaf 7)))) (ask 21 (ask 126 (ask 1 (leaf 5) (leaf 3)) (leaf 7)) (ask 42 (ask 77 (leaf 5) (leaf 7)) (ask 98 part4_3562 part4_3640))))

def part4_3642 : Tree :=
  (ask 203 (ask 18 (leaf 5) (ask 48 (leaf 5) (ask 2 (leaf 3) (leaf 2)))) (ask 5 (leaf 7) (ask 33 (leaf 5) (leaf 7))))

def part4_3643 : Tree :=
  (ask 168 (ask 8 (leaf 5) (ask 18 (leaf 5) (leaf 2))) (ask 35 (leaf 2) (ask 105 (leaf 2) (ask 5 (leaf 7) part4_3524))))

def part4_3644 : Tree :=
  (ask 21 (ask 126 (ask 11 (leaf 5) (leaf 3)) (ask 35 (leaf 2) (leaf 7))) (ask 42 (ask 77 (leaf 5) (leaf 7)) (ask 119 (ask 154 (leaf 5) (leaf 7)) (ask 168 part4_3633 (leaf 7)))))

def part4_3645 : Tree :=
  (ask 168 (ask 31 (leaf 7) (ask 136 (leaf 7) (ask 13 (leaf 5) (leaf 3)))) (leaf 7))

def part4_3646 : Tree :=
  (ask 21 (leaf 3) (leaf 7))

def part4_3647 : Tree :=
  (ask 203 (leaf 5) (leaf 7))

def part4_3648 : Tree :=
  (ask 168 (ask 98 (ask 13 (leaf 5) (ask 43 (leaf 5) (leaf 3))) (ask 105 (leaf 3) (ask 203 (leaf 5) part4_3646))) (ask 21 (ask 126 (ask 1 (leaf 5) (leaf 3)) (ask 35 (leaf 2) (leaf 7))) (ask 77 (ask 182 part4_1443 (leaf 7)) (ask 98 part4_3647 part4_3539))))

def part4_3649 : Tree :=
  (ask 42 (ask 77 (leaf 5) (leaf 7)) (leaf 7))

def part4_3650 : Tree :=
  (ask 22 (ask 112 (ask 8 (ask 15 (leaf 7) (leaf 5)) (leaf 5)) (ask 77 (ask 43 (leaf 7) part4_633) (leaf 7))) (ask 35 (ask 77 (leaf 3) (ask 98 (leaf 3) (leaf 7))) (ask 29 (ask 119 part4_360 (leaf 7)) (ask 21 part4_3553 part4_3649))))

def part4_3651 : Tree :=
  (ask 126 (leaf 5) (leaf 7))

def part4_3652 : Tree :=
  (ask 112 (leaf 5) (leaf 7))

def part4_3653 : Tree :=
  (ask 154 (ask 189 (leaf 5) (leaf 7)) (leaf 7))

def part4_3654 : Tree :=
  (ask 8 (ask 98 (ask 168 (leaf 5) (leaf 7)) (leaf 7)) (ask 15 (ask 35 (ask 70 (leaf 5) (leaf 7)) (leaf 7)) (ask 42 (ask 77 part4_3652 (leaf 7)) (ask 119 part4_3653 (leaf 7)))))

def part4_3655 : Tree :=
  (ask 24 (ask 154 (ask 119 (leaf 5) (ask 189 (leaf 5) (leaf 7))) (ask 66 (ask 21 part4_472 (leaf 7)) (ask 119 part4_3623 (leaf 7)))) (ask 161 (ask 91 (ask 21 (leaf 5) part4_3651) (ask 101 part4_2290 (leaf 7))) (ask 21 (ask 91 part4_3651 (leaf 7)) (ask 1 (leaf 7) part4_3654))))

def part4_3656 : Tree :=
  (ask 84 (ask 119 (ask 154 (ask 4 (leaf 5) part4_3334) (ask 168 part4_3636 part4_3637)) (ask 105 (ask 21 (leaf 3) part4_3638) (ask 168 part4_3639 part4_3641))) (ask 133 (ask 98 (ask 168 (leaf 5) part4_3642) (ask 203 part4_3643 part4_3644)) (ask 3 (ask 10 part4_3645 part4_3648) (ask 17 part4_3650 part4_3655))))

def part4_3657 : Tree :=
  (ask 26 (ask 12 (leaf 7) (ask 9 (leaf 5) (leaf 3))) (leaf 5))

def part4_3658 : Tree :=
  (ask 19 (leaf 5) (ask 54 (leaf 5) (ask 89 (leaf 5) (leaf 7))))

def part4_3659 : Tree :=
  (ask 72 (ask 51 (ask 2 (leaf 7) (leaf 3)) (ask 9 (leaf 5) (leaf 2))) (leaf 5))

def part4_3660 : Tree :=
  (ask 9 (leaf 5) (ask 44 (leaf 5) (ask 79 (leaf 5) (leaf 7))))

def part4_3661 : Tree :=
  (ask 2 (ask 30 (leaf 7) (ask 65 (leaf 7) (leaf 5))) (ask 1 (ask 15 (leaf 7) (leaf 5)) (ask 29 (leaf 5) (ask 64 (leaf 5) (leaf 7)))))

def part4_3662 : Tree :=
  (ask 16 (ask 91 (ask 6 (leaf 5) (leaf 3)) (leaf 7)) (ask 28 (ask 98 (leaf 5) (leaf 7)) (ask 42 (ask 77 (leaf 5) (leaf 7)) (ask 44 part4_2367 (leaf 7)))))

def part4_3663 : Tree :=
  (ask 25 (ask 11 (ask 18 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5))

def part4_3664 : Tree :=
  (ask 109 (leaf 5) (ask 39 (ask 19 (leaf 5) (leaf 3)) (ask 11 (leaf 3) (leaf 7))))

def part4_3665 : Tree :=
  (ask 18 (ask 25 (leaf 7) (ask 130 (leaf 7) (ask 19 (leaf 5) (leaf 3)))) (ask 1 (ask 8 (leaf 7) (leaf 5)) (ask 29 (leaf 5) (ask 64 (leaf 5) (leaf 7)))))

def part4_3666 : Tree :=
  (ask 77 (leaf 5) (leaf 7))

def part4_3667 : Tree :=
  (ask 105 (ask 21 (leaf 3) (ask 42 (leaf 3) (leaf 7))) (ask 18 (ask 168 (ask 13 (leaf 5) (leaf 3)) (leaf 7)) (ask 21 (ask 91 (leaf 5) (leaf 7)) (ask 42 part4_3666 part4_3203))))

def part4_3668 : Tree :=
  (ask 161 (ask 4 (leaf 7) (ask 109 (leaf 7) (ask 1 (leaf 5) (leaf 3)))) (leaf 7))

def part4_3669 : Tree :=
  (ask 22 (leaf 5) (ask 2 (leaf 3) (leaf 2)))

def part4_3670 : Tree :=
  (ask 21 (leaf 5) (leaf 7))

def part4_3671 : Tree :=
  (ask 119 (ask 24 (leaf 5) (leaf 7)) (leaf 7))

def part4_3672 : Tree :=
  (ask 17 (ask 98 (ask 10 (ask 31 (leaf 7) (leaf 3)) (leaf 3)) (ask 10 (leaf 7) (ask 77 part4_3669 part4_3670))) (ask 91 (ask 21 (leaf 5) (ask 126 (leaf 5) (leaf 7))) (ask 38 (ask 98 part4_59 (leaf 7)) (ask 21 part4_3651 part4_3671))))

def part4_3673 : Tree :=
  (ask 28 (ask 98 (leaf 5) (ask 133 (leaf 5) (leaf 7))) (ask 42 (ask 147 (ask 22 (leaf 5) (leaf 3)) (leaf 7)) (ask 98 (ask 133 (leaf 5) (leaf 7)) (ask 119 part4_3616 (leaf 7)))))

def part4_3674 : Tree :=
  (ask 29 (ask 39 (leaf 5) (leaf 7)) (leaf 7))

def part4_3675 : Tree :=
  (ask 8 (ask 28 (ask 98 (leaf 5) (leaf 7)) (leaf 7)) (ask 15 (ask 35 (ask 70 (leaf 5) (leaf 7)) (leaf 7)) (ask 42 (ask 77 part4_3652 (leaf 7)) (ask 4 part4_3674 (leaf 7)))))

def part4_3676 : Tree :=
  (ask 32 (ask 42 (ask 77 (leaf 5) (ask 112 (leaf 5) (leaf 7))) (ask 74 (ask 119 part4_387 (leaf 7)) (ask 77 part4_3652 (leaf 7)))) (ask 119 (ask 4 (ask 39 (leaf 5) part4_3197) (ask 39 part4_3197 (leaf 7))) (ask 21 (ask 91 part4_3651 (leaf 7)) (ask 1 (leaf 7) part4_3675))))

def part4_3677 : Tree :=
  (ask 154 (ask 119 (ask 84 (leaf 5) (ask 5 part4_3657 part4_3658)) (ask 84 (ask 30 part4_3659 part4_3660) (ask 9 part4_3661 part4_3662))) (ask 84 (ask 119 (ask 4 part4_3663 part4_3664) (ask 4 part4_3665 part4_3667)) (ask 11 (ask 130 part4_3668 part4_3672) (ask 18 part4_3673 part4_3676))))

def part4_3678 : Tree :=
  (ask 30 (leaf 7) (ask 12 (leaf 5) (leaf 3)))

def part4_3679 : Tree :=
  (ask 51 (leaf 7) (leaf 3))

def part4_3680 : Tree :=
  (ask 9 (ask 30 (leaf 7) (ask 135 (leaf 7) (ask 51 (leaf 7) part4_2431))) (ask 112 (ask 147 (leaf 5) (ask 177 part4_594 part4_784)) (ask 72 (ask 114 (leaf 7) part4_3678) (ask 30 part4_3679 (leaf 3)))))

def part4_3681 : Tree :=
  (ask 35 (ask 9 (ask 16 (ask 30 (leaf 7) (leaf 3)) (leaf 3)) (leaf 3)) (ask 98 (ask 9 (ask 16 (leaf 7) (leaf 3)) (leaf 3)) (ask 77 (ask 30 (leaf 7) part4_2431) (leaf 7))))

def part4_3682 : Tree :=
  (ask 77 (ask 12 (leaf 5) (ask 27 (leaf 5) (ask 42 (leaf 5) (leaf 3)))) (ask 42 (ask 17 (leaf 5) (ask 27 (leaf 5) (leaf 2))) (ask 112 (leaf 5) (leaf 7))))

def part4_3683 : Tree :=
  (ask 98 (leaf 3) (leaf 7))

def part4_3684 : Tree :=
  (ask 42 (ask 112 (leaf 5) (leaf 7)) (ask 84 (ask 119 (leaf 5) (leaf 7)) (leaf 7)))

def part4_3685 : Tree :=
  (ask 77 (ask 42 (ask 27 (leaf 5) (ask 57 (leaf 5) part4_784)) (ask 35 (leaf 3) (ask 112 (leaf 5) part4_3683))) (ask 70 (ask 28 (leaf 2) (ask 42 (leaf 2) (leaf 7))) (ask 98 (ask 203 part4_220 part4_3552) (ask 21 part4_3553 part4_3684))))

def part4_3686 : Tree :=
  (ask 84 (ask 16 (leaf 7) (ask 51 (leaf 7) (ask 86 (leaf 7) (leaf 5)))) (leaf 7))

def part4_3687 : Tree :=
  (ask 98 (leaf 5) (leaf 7))

def part4_3688 : Tree :=
  (ask 114 (leaf 7) (ask 35 (ask 105 (leaf 5) (ask 77 (leaf 3) (leaf 7))) (ask 21 (ask 91 (leaf 5) (leaf 7)) (ask 28 part4_3687 part4_3649))))

def part4_3689 : Tree :=
  (ask 45 (leaf 7) (ask 18 (leaf 5) (leaf 3)))

def part4_3690 : Tree :=
  (ask 77 (ask 12 (leaf 5) (leaf 3)) (leaf 7))

def part4_3691 : Tree :=
  (ask 21 (ask 91 (leaf 5) (leaf 7)) (ask 28 (ask 98 (leaf 5) (leaf 7)) (ask 84 (ask 119 (leaf 5) (leaf 7)) (leaf 7))))

def part4_3692 : Tree :=
  (ask 120 (ask 98 (ask 15 (leaf 7) (ask 183 part4_115 part4_784)) (leaf 7)) (ask 3 (ask 168 (ask 10 part4_501 (leaf 5)) (ask 98 part4_3689 (leaf 7))) (ask 35 (ask 77 (leaf 3) part4_3683) (ask 17 part4_3690 part4_3691))))

def part4_3693 : Tree :=
  (ask 84 (ask 119 (leaf 5) (leaf 7)) (leaf 7))

def part4_3694 : Tree :=
  (ask 112 (leaf 5) (ask 147 (leaf 5) (leaf 7)))

def part4_3695 : Tree :=
  (ask 112 (ask 147 (leaf 5) (leaf 7)) (leaf 7))

def part4_3696 : Tree :=
  (ask 98 (ask 133 (leaf 5) (leaf 7)) (leaf 7))

def part4_3697 : Tree :=
  (ask 12 (ask 77 (ask 112 (leaf 5) (leaf 7)) (leaf 7)) (ask 19 (ask 84 (ask 119 (leaf 5) (leaf 7)) (leaf 7)) (ask 21 (ask 91 part4_3651 (leaf 7)) (ask 28 part4_3696 (leaf 7)))))

def part4_3698 : Tree :=
  (ask 1 (ask 21 (ask 91 (leaf 5) (ask 126 (leaf 5) (leaf 7))) (ask 91 (ask 196 part4_211 (leaf 7)) (ask 42 part4_3666 part4_3693))) (ask 29 (ask 84 (ask 119 (leaf 5) part4_3602) (ask 92 part4_3690 part4_3539)) (ask 42 (ask 77 part4_3694 part4_3695) (ask 5 (leaf 7) part4_3697))))

def part4_3699 : Tree :=
  (ask 91 (leaf 5) (ask 161 (leaf 5) (ask 196 (leaf 5) (leaf 7))))

def part4_3700 : Tree :=
  (ask 196 (leaf 5) (leaf 7))

def part4_3701 : Tree :=
  (ask 161 (ask 91 (leaf 5) (ask 196 (leaf 5) (leaf 7))) (ask 28 (ask 133 (ask 3 (leaf 5) (leaf 3)) (leaf 7)) (ask 84 (ask 119 (leaf 5) (leaf 7)) (ask 91 part4_3700 (leaf 7)))))

def part4_3702 : Tree :=
  (ask 91 (leaf 3) (leaf 7))

def part4_3703 : Tree :=
  (ask 168 (leaf 5) (leaf 7))

def part4_3704 : Tree :=
  (ask 133 (ask 168 (ask 3 (leaf 5) (ask 18 (leaf 5) (leaf 3))) (ask 70 (leaf 3) (ask 98 (leaf 5) part4_3702))) (ask 154 (ask 84 (ask 9 (leaf 5) (leaf 2)) (ask 70 (leaf 3) (leaf 7))) (ask 91 (ask 126 (leaf 5) (leaf 7)) (ask 98 part4_3703 (leaf 7)))))

def part4_3705 : Tree :=
  (ask 70 (leaf 3) (leaf 7))

def part4_3706 : Tree :=
  (ask 35 (ask 77 (leaf 3) (leaf 7)) (leaf 7))

def part4_3707 : Tree :=
  (ask 77 (ask 112 (leaf 5) (leaf 7)) (leaf 7))

def part4_3708 : Tree :=
  (ask 84 (ask 154 (ask 5 (leaf 7) (ask 19 (leaf 5) (leaf 7))) (leaf 7)) (ask 98 (ask 133 (ask 168 (leaf 5) (leaf 7)) (leaf 7)) (ask 126 (ask 161 part4_3700 (leaf 7)) (leaf 7))))

def part4_3709 : Tree :=
  (ask 91 (ask 126 (ask 161 (leaf 5) (ask 196 (leaf 5) (leaf 7))) (ask 154 (ask 84 (leaf 5) part4_3705) (ask 161 part4_3700 (leaf 7)))) (ask 119 (ask 84 (ask 154 (leaf 5) part4_3616) (ask 154 part4_3616 part4_3706)) (ask 35 (ask 70 part4_3538 (leaf 7)) (ask 42 part4_3707 part4_3708))))

def part4_3710 : Tree :=
  (ask 168 (ask 98 (leaf 5) (ask 133 (leaf 5) (ask 203 (leaf 5) (leaf 7)))) (ask 133 (ask 98 (leaf 5) (ask 203 (leaf 5) (leaf 7))) (ask 44 (ask 119 part4_387 (leaf 7)) (ask 98 part4_3647 (leaf 7)))))

def part4_3711 : Tree :=
  (ask 84 (leaf 5) (ask 35 (leaf 3) (leaf 7)))

def part4_3712 : Tree :=
  (ask 203 (ask 13 (leaf 5) (leaf 3)) (leaf 7))

def part4_3713 : Tree :=
  (ask 8 (ask 98 (ask 133 (leaf 5) (leaf 7)) (leaf 7)) (ask 15 (ask 35 (ask 70 (leaf 5) (leaf 7)) (leaf 7)) (ask 42 (ask 77 part4_3652 (leaf 7)) (ask 84 part4_3539 (leaf 7)))))

def part4_3714 : Tree :=
  (ask 44 (ask 98 (ask 35 (leaf 3) (ask 119 part4_360 part4_3562)) (ask 154 (ask 84 (leaf 5) part4_3563) (ask 119 part4_3711 (leaf 7)))) (ask 128 (ask 133 (ask 98 (leaf 5) part4_3703) (ask 98 part4_3712 (leaf 7))) (ask 21 (ask 91 part4_3651 (leaf 7)) (ask 1 (leaf 7) part4_3713))))

def part4_3715 : Tree :=
  (ask 44 (leaf 5) (ask 21 (leaf 3) (leaf 7)))

def part4_3716 : Tree :=
  (ask 154 (ask 29 (leaf 5) (leaf 7)) (leaf 7))

def part4_3717 : Tree :=
  (ask 8 (ask 28 (ask 98 (leaf 5) (leaf 7)) (leaf 7)) (ask 15 (ask 35 (ask 70 (leaf 5) (leaf 7)) (leaf 7)) (ask 42 (ask 77 part4_3652 (leaf 7)) (ask 84 part4_3716 (leaf 7)))))

def part4_3718 : Tree :=
  (ask 119 (ask 84 (ask 154 (leaf 5) (ask 44 (leaf 5) part4_2367)) (ask 154 (ask 44 (leaf 5) part4_2367) (ask 44 part4_2367 (leaf 7)))) (ask 114 (ask 154 (ask 84 (leaf 5) part4_2368) (ask 84 part4_3715 (leaf 7))) (ask 21 (ask 91 part4_3651 (leaf 7)) (ask 1 (leaf 7) part4_3717))))

def part4_3719 : Tree :=
  (ask 163 (ask 3 (leaf 5) (leaf 3)) (leaf 7))

def part4_3720 : Tree :=
  (ask 51 (leaf 5) (leaf 7))

def part4_3721 : Tree :=
  (ask 8 (ask 98 (ask 168 (leaf 5) (leaf 7)) (leaf 7)) (ask 15 (ask 35 (ask 70 (leaf 5) (leaf 7)) (leaf 7)) (ask 42 (ask 77 part4_3652 (leaf 7)) (ask 84 part4_3539 (leaf 7)))))

def part4_3722 : Tree :=
  (ask 105 (leaf 5) (ask 175 (leaf 5) (leaf 7)))

def part4_3723 : Tree :=
  (ask 170 (ask 175 (leaf 5) (ask 77 (leaf 3) (leaf 7))) (leaf 7))

def part4_3724 : Tree :=
  (ask 119 (ask 44 (leaf 5) (leaf 7)) (leaf 7))

def part4_3725 : Tree :=
  (ask 10 (ask 70 (ask 30 (leaf 5) (leaf 7)) (leaf 7)) (ask 17 (ask 42 (ask 37 (leaf 5) (leaf 7)) (leaf 7)) (ask 21 (ask 51 part4_3553 (leaf 7)) (ask 84 part4_3724 (leaf 7)))))

def part4_3726 : Tree :=
  (ask 126 (ask 161 (leaf 5) (ask 196 (leaf 5) (leaf 7))) (ask 161 (ask 196 (leaf 5) (leaf 7)) (leaf 7)))

def part4_3727 : Tree :=
  (ask 42 (ask 77 (ask 112 (leaf 5) (leaf 7)) (leaf 7)) (ask 84 (ask 119 (ask 154 (leaf 5) (leaf 7)) (leaf 7)) (ask 126 (ask 161 part4_3700 (leaf 7)) (leaf 7))))

def part4_3728 : Tree :=
  (ask 182 (leaf 5) (leaf 7))

def part4_3729 : Tree :=
  (ask 77 (ask 112 (ask 147 (leaf 5) (ask 182 (leaf 5) (leaf 7))) (ask 147 (ask 182 (leaf 5) (leaf 7)) (leaf 7))) (ask 84 (ask 119 (ask 154 (leaf 5) (leaf 7)) (leaf 7)) (ask 112 (ask 147 part4_3728 (leaf 7)) (leaf 7))))

def part4_3730 : Tree :=
  (ask 77 (ask 112 (ask 147 (leaf 5) (leaf 7)) (leaf 7)) (leaf 7))

def part4_3731 : Tree :=
  (ask 161 (leaf 5) (leaf 7))

def part4_3732 : Tree :=
  (ask 168 (ask 203 (leaf 5) (leaf 7)) (leaf 7))

def part4_3733 : Tree :=
  (ask 19 (ask 119 (ask 154 (ask 44 (leaf 5) (leaf 7)) (leaf 7)) (leaf 7)) (ask 26 (ask 91 (ask 126 part4_3731 (leaf 7)) (leaf 7)) (ask 98 (ask 133 part4_3732 (leaf 7)) (leaf 7))))

def part4_3734 : Tree :=
  (ask 84 (ask 119 (ask 154 (ask 44 (leaf 5) part4_2367) (ask 44 part4_2367 (leaf 7))) (ask 154 (ask 44 part4_2367 (leaf 7)) (leaf 7))) (ask 70 (ask 105 (ask 175 part4_1165 (leaf 7)) (leaf 7)) (ask 5 (leaf 7) (ask 12 part4_3730 part4_3733))))

def part4_3735 : Tree :=
  (ask 28 (ask 133 (ask 93 (ask 98 (leaf 5) part4_3703) (ask 58 part4_3719 (leaf 7))) (ask 21 (ask 91 part4_3720 (leaf 7)) (ask 1 (leaf 7) part4_3721))) (ask 35 (ask 65 (ask 70 part4_3722 part4_3723) (ask 3 (leaf 7) part4_3725)) (ask 21 (ask 91 part4_3726 part4_3727) (ask 42 part4_3729 part4_3734))))

def part4_3736 : Tree :=
  (ask 2 (ask 182 (ask 65 (ask 142 part4_3680 part4_3681) (ask 147 part4_3682 part4_3685)) (ask 135 (ask 9 part4_3686 part4_3688) (ask 8 part4_3692 part4_3698))) (ask 16 (ask 21 (ask 126 part4_3699 part4_3701) (ask 28 part4_3704 part4_3709)) (ask 23 (ask 28 part4_3710 part4_3714) (ask 9 part4_3718 part4_3735))))

def part4_3737 : Tree :=
  (ask 140 (ask 77 (ask 6 (ask 76 part4_3484 part4_3489) (ask 41 part4_3495 part4_3507)) (ask 182 (ask 5 part4_3518 part4_3527) (ask 56 part4_3541 part4_3570))) (ask 56 (ask 126 (ask 196 part4_3579 part4_3591) (ask 182 part4_3605 part4_3627)) (ask 63 (ask 28 part4_3635 part4_3656) (ask 189 part4_3677 part4_3736))))

def part4_3738 : Tree :=
  (ask 44 (ask 58 (ask 65 (ask 72 part4_1481 part4_30) (ask 135 (leaf 7) (leaf 5))) (ask 93 (leaf 7) (leaf 5))) (ask 79 (ask 114 (leaf 7) (leaf 5)) (leaf 5)))

def part4_3739 : Tree :=
  (ask 72 (ask 79 (ask 107 (leaf 7) (leaf 5)) (ask 10 (leaf 5) (leaf 3))) (leaf 5))

def part4_3740 : Tree :=
  (ask 72 (ask 44 (ask 65 (leaf 7) (leaf 5)) (leaf 5)) (ask 3 (leaf 5) (leaf 3)))

def part4_3741 : Tree :=
  (ask 30 (ask 37 (ask 58 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5))

def part4_3742 : Tree :=
  (ask 37 (ask 23 (ask 44 (ask 135 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5)) (ask 1 (leaf 5) (leaf 3)))

def part4_3743 : Tree :=
  (ask 46 (leaf 5) (ask 8 (leaf 3) (leaf 2)))

def part4_3744 : Tree :=
  (ask 100 (ask 23 (ask 30 (ask 37 part4_3738 part4_3739) (ask 205 part4_3740 (leaf 5))) (ask 93 (ask 44 part4_3741 part4_314) (ask 1 (leaf 5) part4_2225))) (ask 65 (ask 30 (ask 16 part4_3742 (leaf 3)) (ask 16 (leaf 5) part4_3743)) (ask 1 (leaf 5) (ask 16 (leaf 5) part4_3067))))

def part4_3745 : Tree :=
  (ask 27 (ask 34 (ask 55 (leaf 7) (leaf 5)) (ask 13 (leaf 5) (leaf 3))) (ask 3 (leaf 5) (ask 5 (leaf 3) (leaf 2))))

def part4_3746 : Tree :=
  (ask 6 (ask 36 (leaf 5) (leaf 3)) (leaf 3))

def part4_3747 : Tree :=
  (ask 51 (leaf 5) (ask 81 (leaf 5) (ask 5 (leaf 3) (leaf 2))))

def part4_3748 : Tree :=
  (ask 1 (ask 31 (leaf 5) (leaf 2)) (leaf 2))

def part4_3749 : Tree :=
  (ask 111 (leaf 5) (ask 5 (leaf 3) (leaf 2)))

def part4_3750 : Tree :=
  (ask 11 (leaf 5) (ask 31 (leaf 5) (leaf 2)))

def part4_3751 : Tree :=
  (ask 36 (leaf 5) (ask 51 (leaf 5) (leaf 3)))

def part4_3752 : Tree :=
  (ask 13 (ask 3 (leaf 5) (leaf 3)) (ask 27 (leaf 5) (ask 76 (leaf 5) (leaf 7))))

def part4_3753 : Tree :=
  (ask 20 (ask 104 (ask 209 (ask 48 part4_3745 part4_3746) (ask 11 part4_3747 part4_3748)) (ask 51 (leaf 5) (ask 81 (leaf 5) part4_3749))) (ask 111 (leaf 5) (ask 6 (ask 1 (leaf 5) part4_3750) (ask 41 part4_3751 part4_3752))))

def part4_3754 : Tree :=
  (ask 18 (ask 25 (ask 32 (ask 39 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5)) (ask 6 (leaf 5) (leaf 3)))

def part4_3755 : Tree :=
  (ask 11 (leaf 5) (ask 41 (leaf 5) (ask 1 (leaf 3) (leaf 2))))

def part4_3756 : Tree :=
  (ask 16 (leaf 5) (ask 26 (leaf 5) (ask 36 (leaf 5) (leaf 2))))

def part4_3757 : Tree :=
  (ask 1 (leaf 5) (ask 16 (leaf 5) (ask 31 (leaf 5) (leaf 3))))

def part4_3758 : Tree :=
  (ask 116 (leaf 5) (ask 18 (ask 13 (leaf 5) (leaf 3)) (ask 81 (leaf 5) (leaf 7))))

def part4_3759 : Tree :=
  (ask 4 (ask 172 (ask 130 (ask 137 part4_3754 part4_3755) (leaf 5)) (leaf 5)) (ask 46 (leaf 5) (ask 151 (ask 6 (leaf 5) part4_3756) (ask 11 part4_3757 part4_3758))))

def part4_3760 : Tree :=
  (ask 146 (leaf 5) (ask 176 (leaf 5) (ask 4 (leaf 3) (leaf 2))))

def part4_3761 : Tree :=
  (ask 116 (leaf 5) (ask 146 (leaf 5) (ask 6 (leaf 3) (leaf 2))))

def part4_3762 : Tree :=
  (ask 23 (ask 8 (leaf 5) (leaf 2)) (ask 121 (leaf 5) (leaf 7)))

def part4_3763 : Tree :=
  (ask 26 (leaf 5) (ask 41 (leaf 5) (ask 71 (leaf 5) (leaf 3))))

def part4_3764 : Tree :=
  (ask 26 (ask 41 (leaf 5) (ask 71 (leaf 5) (leaf 3))) (ask 41 (ask 71 (leaf 5) (leaf 3)) (leaf 3)))

def part4_3765 : Tree :=
  (ask 37 (leaf 3) (ask 58 (ask 8 (leaf 5) (leaf 3)) (ask 121 (leaf 5) (leaf 7))))

def part4_3766 : Tree :=
  (ask 72 (leaf 3) (ask 51 (ask 11 (leaf 5) (leaf 3)) (ask 23 (leaf 5) (leaf 7))))

def part4_3767 : Tree :=
  (ask 23 (leaf 5) (ask 58 (leaf 5) (leaf 7)))

def part4_3768 : Tree :=
  (ask 9 (ask 114 (ask 29 (leaf 5) (leaf 3)) (ask 23 (leaf 2) (leaf 7))) (ask 58 (ask 163 (ask 8 (leaf 5) (leaf 3)) (leaf 7)) (ask 30 (ask 65 (leaf 5) (leaf 7)) (ask 51 part4_1440 (leaf 7)))))

def part4_3769 : Tree :=
  (ask 191 (ask 16 (ask 26 (leaf 5) (ask 116 (leaf 5) part4_3760)) (ask 156 (ask 26 (leaf 5) part4_3761) (ask 51 part4_3026 part4_3762))) (ask 16 (ask 51 (ask 11 part4_3763 part4_3764) (ask 156 part4_2042 part4_3765)) (ask 156 (ask 121 part4_2042 part4_3766) (ask 128 part4_3767 part4_3768))))

def part4_3770 : Tree :=
  (ask 44 (ask 58 (ask 30 (leaf 7) (leaf 5)) (ask 4 (leaf 5) (leaf 3))) (ask 2 (leaf 5) (ask 6 (leaf 3) (leaf 2))))

def part4_3771 : Tree :=
  (ask 16 (leaf 5) (ask 46 (leaf 5) (ask 12 (leaf 3) (leaf 2))))

def part4_3772 : Tree :=
  (ask 16 (ask 26 (leaf 5) (leaf 2)) (leaf 2))

def part4_3773 : Tree :=
  (ask 76 (leaf 5) (ask 6 (leaf 3) (leaf 2)))

def part4_3774 : Tree :=
  (ask 26 (leaf 5) (ask 36 (leaf 5) (leaf 2)))

def part4_3775 : Tree :=
  (ask 1 (leaf 5) (ask 31 (leaf 5) (leaf 3)))

def part4_3776 : Tree :=
  (ask 23 (ask 13 (leaf 5) (leaf 3)) (ask 86 (leaf 5) (leaf 7)))

def part4_3777 : Tree :=
  (ask 9 (ask 135 (ask 72 (ask 37 part4_3770 part4_3477) (ask 6 part4_3771 part4_3772)) (ask 16 (leaf 5) (ask 46 (leaf 5) part4_3773))) (ask 16 (leaf 5) (ask 121 (ask 6 (leaf 5) part4_3774) (ask 51 part4_3775 part4_3776))))

def part4_3778 : Tree :=
  (ask 119 (ask 2 (leaf 3) (ask 8 (leaf 3) (leaf 2))) (ask 19 (leaf 7) (ask 1 (leaf 5) (leaf 3))))

def part4_3779 : Tree :=
  (ask 86 (ask 6 (leaf 5) (ask 36 (leaf 5) (ask 2 (leaf 3) (leaf 2)))) (ask 6 (ask 16 (leaf 5) (leaf 2)) (leaf 2)))

def part4_3780 : Tree :=
  (ask 176 (ask 50 (ask 1 (leaf 7) (leaf 3)) (ask 6 (leaf 5) (leaf 2))) (leaf 2))

def part4_3781 : Tree :=
  (ask 96 (leaf 5) (ask 33 (ask 8 (leaf 5) (leaf 2)) (ask 61 (leaf 5) (leaf 7))))

def part4_3782 : Tree :=
  (ask 133 (ask 8 (leaf 5) (leaf 2)) (ask 5 (leaf 7) (ask 26 (leaf 5) (leaf 7))))

def part4_3783 : Tree :=
  (ask 2 (ask 23 (leaf 7) (leaf 5)) (ask 16 (leaf 5) (ask 51 (leaf 5) (leaf 7))))

def part4_3784 : Tree :=
  (ask 28 (ask 3 (leaf 5) (leaf 3)) (ask 35 (leaf 2) (leaf 7)))

def part4_3785 : Tree :=
  (ask 76 (leaf 5) (leaf 7))

def part4_3786 : Tree :=
  (ask 35 (ask 140 (ask 15 (leaf 5) (leaf 3)) (leaf 7)) (ask 42 (ask 77 (leaf 5) (leaf 7)) (ask 49 (ask 84 (leaf 5) (leaf 7)) (ask 41 part4_3785 (leaf 7)))))

def part4_3787 : Tree :=
  (ask 161 (ask 26 (ask 5 (ask 152 part4_3778 part4_3779) (ask 6 (leaf 5) part4_3027)) (ask 19 (ask 6 part4_3061 (leaf 2)) (ask 29 part4_3780 part4_3781))) (ask 63 (ask 168 (ask 8 (leaf 5) part4_1879) (ask 35 (leaf 2) part4_3782)) (ask 6 (ask 13 part4_1263 part4_3783) (ask 13 part4_3784 part4_3786))))

def part4_3788 : Tree :=
  (ask 58 (leaf 5) (ask 88 (leaf 5) (ask 2 (leaf 3) (leaf 2))))

def part4_3789 : Tree :=
  (ask 118 (ask 34 (leaf 7) (ask 43 (leaf 5) (leaf 3))) (leaf 3))

def part4_3790 : Tree :=
  (ask 118 (leaf 5) (ask 1 (ask 15 (leaf 7) (leaf 5)) (ask 28 (leaf 5) (leaf 3))))

def part4_3791 : Tree :=
  (ask 90 (leaf 3) (ask 6 (ask 1 (leaf 5) (leaf 3)) (ask 83 (ask 28 (leaf 5) (leaf 3)) (leaf 7))))

def part4_3792 : Tree :=
  (ask 126 (ask 1 (leaf 5) (leaf 3)) (ask 28 (leaf 5) (ask 77 (leaf 5) (leaf 7))))

def part4_3793 : Tree :=
  (ask 30 (ask 16 (leaf 7) (ask 58 (leaf 7) (ask 6 (leaf 3) (leaf 2)))) (ask 2 (ask 16 (leaf 7) (leaf 2)) (leaf 2)))

def part4_3794 : Tree :=
  (ask 147 (ask 6 (leaf 3) (ask 12 (leaf 3) (leaf 2))) (ask 84 (ask 4 (leaf 5) (leaf 3)) (ask 28 (leaf 5) (ask 126 (leaf 5) (leaf 7)))))

def part4_3795 : Tree :=
  (ask 16 (leaf 5) (ask 203 (ask 28 (leaf 5) (ask 2 (leaf 3) (leaf 2))) (ask 126 (leaf 5) (leaf 7))))

def part4_3796 : Tree :=
  (ask 28 (ask 133 (leaf 5) (ask 168 (leaf 5) (leaf 7))) (ask 30 (ask 105 (ask 10 (leaf 5) (leaf 3)) (leaf 7)) (ask 126 (ask 16 (leaf 5) (leaf 7)) (ask 133 part4_3703 (leaf 7)))))

def part4_3797 : Tree :=
  (ask 98 (ask 13 (ask 28 (ask 43 (leaf 5) part4_1847) (ask 133 part4_3788 part4_3789)) (ask 20 (ask 28 part4_1674 (leaf 3)) (ask 43 part4_3790 part4_3791))) (ask 42 (ask 84 (leaf 3) (ask 189 part4_1299 part4_3792)) (ask 9 (ask 37 part4_3793 part4_3794) (ask 161 part4_3795 part4_3796))))

def part4_3798 : Tree :=
  (ask 29 (ask 15 (ask 22 (leaf 7) (leaf 3)) (ask 16 (leaf 5) (leaf 3))) (leaf 5))

def part4_3799 : Tree :=
  (ask 106 (leaf 5) (ask 37 (leaf 7) (ask 31 (leaf 5) (leaf 3))))

def part4_3800 : Tree :=
  (ask 35 (leaf 3) (ask 36 (ask 31 (leaf 5) (leaf 3)) (ask 77 (leaf 3) (leaf 7))))

def part4_3801 : Tree :=
  (ask 140 (leaf 3) (ask 203 (ask 13 (leaf 5) (leaf 3)) (ask 5 (leaf 7) (ask 26 (leaf 5) (leaf 7)))))

def part4_3802 : Tree :=
  (ask 182 (ask 19 (ask 12 (leaf 7) (leaf 3)) (leaf 3)) (ask 82 (leaf 7) (ask 35 (ask 10 (leaf 5) part4_1551) (ask 2 (leaf 7) part4_3074))))

def part4_3803 : Tree :=
  (ask 61 (ask 2 (ask 23 (leaf 7) (leaf 5)) (ask 16 (leaf 5) (ask 51 (leaf 5) (leaf 7)))) (ask 77 (ask 182 (ask 22 (leaf 5) (leaf 3)) (leaf 7)) (ask 49 (ask 84 (leaf 5) (leaf 7)) (ask 26 part4_1900 (leaf 7)))))

def part4_3804 : Tree :=
  (ask 121 (leaf 7) (ask 77 (ask 22 (leaf 5) (leaf 3)) (ask 49 (leaf 5) (leaf 7))))

def part4_3805 : Tree :=
  (ask 42 (ask 22 (leaf 5) (ask 37 (leaf 5) (leaf 3))) (ask 119 (leaf 3) (ask 182 (ask 22 (leaf 5) (leaf 3)) (leaf 7))))

def part4_3806 : Tree :=
  (ask 3 (leaf 7) (ask 31 (leaf 5) (leaf 7)))

def part4_3807 : Tree :=
  (ask 42 (ask 147 (ask 22 (leaf 5) (leaf 3)) (ask 28 (leaf 2) (leaf 7))) (ask 35 (ask 140 (ask 10 (leaf 5) (leaf 3)) (leaf 7)) (ask 28 (ask 98 (leaf 5) (leaf 7)) (ask 126 part4_3806 (leaf 7)))))

def part4_3808 : Tree :=
  (ask 49 (ask 32 (ask 11 (leaf 7) (leaf 5)) (leaf 5)) (ask 84 (ask 67 (leaf 7) (ask 19 (leaf 5) (leaf 3))) (leaf 7)))

def part4_3809 : Tree :=
  (ask 126 (ask 11 (leaf 5) (leaf 7)) (leaf 7))

def part4_3810 : Tree :=
  (ask 42 (ask 84 (leaf 3) (ask 105 (leaf 3) (leaf 7))) (ask 18 (ask 168 (ask 13 (leaf 5) (leaf 3)) (leaf 7)) (ask 35 (ask 70 (leaf 5) (leaf 7)) (ask 49 part4_3609 part4_3809))))

def part4_3811 : Tree :=
  (ask 28 (ask 98 (leaf 5) (ask 133 (leaf 5) (leaf 7))) (ask 65 (ask 35 (ask 10 (leaf 5) (leaf 3)) (leaf 7)) (ask 98 (ask 133 (leaf 5) (leaf 7)) (ask 126 part4_3074 (leaf 7)))))

def part4_3812 : Tree :=
  (ask 140 (leaf 5) (leaf 7))

def part4_3813 : Tree :=
  (ask 31 (ask 51 (leaf 5) (leaf 7)) (leaf 7))

def part4_3814 : Tree :=
  (ask 10 (ask 35 (ask 70 (leaf 5) (leaf 7)) (leaf 7)) (ask 17 (ask 42 (ask 77 (leaf 5) (leaf 7)) (leaf 7)) (ask 49 (ask 84 part4_3563 (leaf 7)) (ask 16 part4_3813 (leaf 7)))))

def part4_3815 : Tree :=
  (ask 105 (ask 35 (ask 30 (leaf 5) (ask 65 (leaf 5) (leaf 7))) (ask 126 (ask 51 part4_314 (leaf 7)) (ask 70 part4_3812 (leaf 7)))) (ask 126 (ask 16 (ask 51 (leaf 5) part4_3458) (ask 51 part4_3458 (leaf 7))) (ask 28 (ask 98 part4_3562 (leaf 7)) (ask 3 (leaf 7) part4_3814))))

def part4_3816 : Tree :=
  (ask 161 (ask 126 (ask 1 (ask 8 part4_3798 (leaf 5)) (ask 16 part4_3799 part4_3800)) (ask 98 (ask 35 (leaf 3) part4_3801) (ask 5 part4_3802 part4_3803))) (ask 2 (ask 79 (ask 16 (leaf 7) part4_3804) (ask 77 part4_3805 part4_3807)) (ask 9 (ask 4 part4_3808 part4_3810) (ask 23 part4_3811 part4_3815))))

def part4_3817 : Tree :=
  (ask 2 (ask 23 (ask 30 (ask 44 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5)) (ask 26 (leaf 5) (ask 4 (leaf 3) (leaf 2))))

def part4_3818 : Tree :=
  (ask 46 (leaf 5) (ask 76 (leaf 5) (ask 6 (leaf 3) (leaf 2))))

def part4_3819 : Tree :=
  (ask 116 (leaf 5) (ask 146 (leaf 5) (ask 12 (leaf 3) (leaf 2))))

def part4_3820 : Tree :=
  (ask 18 (ask 12 (leaf 3) (ask 8 (leaf 5) (ask 24 (leaf 3) (leaf 2)))) (ask 36 (ask 116 (leaf 5) (ask 12 (leaf 3) (leaf 2))) (leaf 2)))

def part4_3821 : Tree :=
  (ask 66 (ask 26 (leaf 5) (ask 12 (leaf 3) (leaf 2))) (leaf 2))

def part4_3822 : Tree :=
  (ask 116 (leaf 5) (ask 146 (leaf 5) (ask 4 (leaf 3) (leaf 2))))

def part4_3823 : Tree :=
  (ask 26 (leaf 5) (ask 116 (leaf 5) (ask 6 (leaf 3) (leaf 2))))

def part4_3824 : Tree :=
  (ask 79 (leaf 2) (ask 23 (ask 8 (leaf 5) (leaf 2)) (ask 51 (leaf 5) (leaf 7))))

def part4_3825 : Tree :=
  (ask 9 (ask 86 (ask 37 (ask 100 part4_3817 part4_3082) (ask 16 (leaf 5) part4_3818)) (ask 6 (ask 26 part4_3819 part4_3820) (ask 36 part4_3821 (leaf 2)))) (ask 86 (ask 6 (leaf 5) (ask 16 (leaf 5) part4_3774)) (ask 16 (ask 26 (leaf 5) part4_3822) (ask 156 part4_3823 part4_3824))))

def part4_3826 : Tree :=
  (ask 12 (ask 74 (leaf 7) (ask 41 (leaf 5) (leaf 3))) (leaf 5))

def part4_3827 : Tree :=
  (ask 82 (leaf 3) (ask 102 (ask 32 (leaf 7) (leaf 3)) (ask 6 (leaf 5) (leaf 2))))

def part4_3828 : Tree :=
  (ask 41 (leaf 5) (ask 71 (leaf 5) (leaf 3)))

def part4_3829 : Tree :=
  (ask 41 (ask 71 (leaf 5) (leaf 3)) (leaf 3))

def part4_3830 : Tree :=
  (ask 116 (leaf 5) (ask 68 (ask 19 (leaf 7) (leaf 5)) (ask 41 (leaf 5) (leaf 3))))

def part4_3831 : Tree :=
  (ask 39 (leaf 3) (ask 18 (ask 8 (leaf 5) (leaf 3)) (ask 46 (ask 41 (leaf 5) (leaf 3)) (leaf 7))))

def part4_3832 : Tree :=
  (ask 63 (ask 8 (leaf 5) (leaf 3)) (ask 77 (leaf 5) (ask 4 (leaf 7) (ask 11 (leaf 5) (leaf 7)))))

def part4_3833 : Tree :=
  (ask 30 (ask 2 (leaf 7) (ask 44 (leaf 7) (ask 6 (leaf 3) (leaf 2)))) (ask 2 (ask 16 (leaf 7) (leaf 2)) (leaf 2)))

def part4_3834 : Tree :=
  (ask 147 (ask 6 (leaf 3) (ask 12 (leaf 3) (leaf 2))) (ask 63 (ask 8 (leaf 5) (leaf 3)) (ask 49 (leaf 5) (ask 2 (leaf 7) part4_3074))))

def part4_3835 : Tree :=
  (ask 98 (leaf 5) (ask 51 (ask 26 (leaf 5) (ask 6 (leaf 3) (leaf 2))) (ask 28 (leaf 5) (leaf 7))))

def part4_3836 : Tree :=
  (ask 86 (ask 3 (ask 17 (leaf 7) (leaf 5)) (ask 31 (leaf 5) (ask 66 (leaf 5) (leaf 7)))) (ask 28 (ask 133 (ask 8 (leaf 5) (leaf 3)) (leaf 7)) (ask 35 (ask 70 (leaf 5) (leaf 7)) (ask 16 part4_3720 (leaf 7)))))

def part4_3837 : Tree :=
  (ask 196 (ask 11 (ask 25 (ask 26 part4_3826 part4_3827) (ask 26 (leaf 5) part4_3828)) (ask 4 (ask 26 part4_3829 (leaf 3)) (ask 26 part4_3830 part4_3831))) (ask 42 (ask 84 (leaf 3) (ask 189 part4_1299 part4_3832)) (ask 9 (ask 107 part4_3833 part4_3834) (ask 63 part4_3835 part4_3836))))

def part4_3838 : Tree :=
  (ask 10 (ask 16 (leaf 3) (leaf 2)) (leaf 2))

def part4_3839 : Tree :=
  (ask 2 (ask 8 (leaf 3) (leaf 2)) (leaf 2))

def part4_3840 : Tree :=
  (ask 63 (ask 8 (leaf 5) (leaf 2)) (ask 42 (leaf 5) (ask 70 (leaf 5) (ask 161 (leaf 5) (leaf 7)))))

def part4_3841 : Tree :=
  (ask 22 (leaf 3) (ask 8 (leaf 5) (ask 4 (leaf 3) (leaf 2))))

def part4_3842 : Tree :=
  (ask 63 (leaf 2) (ask 175 (ask 30 (leaf 5) (ask 4 (leaf 3) (leaf 2))) (ask 84 (leaf 5) (ask 161 (leaf 5) (leaf 7)))))

def part4_3843 : Tree :=
  (ask 8 (leaf 5) (ask 38 (leaf 5) (ask 6 (leaf 3) (leaf 2))))

def part4_3844 : Tree :=
  (ask 119 (leaf 2) (ask 105 (ask 10 (leaf 5) (leaf 2)) (ask 28 (leaf 5) (ask 161 (leaf 5) (leaf 7)))))

def part4_3845 : Tree :=
  (ask 140 (leaf 5) (ask 70 (ask 5 (leaf 5) (leaf 3)) (ask 161 (ask 6 (leaf 5) (leaf 2)) (leaf 7))))

def part4_3846 : Tree :=
  (ask 161 (ask 196 (leaf 5) (ask 2 (leaf 7) (ask 16 (leaf 5) (leaf 7)))) (ask 28 (ask 98 (leaf 5) (leaf 7)) (ask 70 (ask 105 (leaf 5) (leaf 7)) (ask 196 part4_3098 (leaf 7)))))

def part4_3847 : Tree :=
  (ask 77 (ask 189 (leaf 2) (ask 49 (ask 4 part4_3838 (leaf 2)) (ask 119 part4_3839 part4_3840))) (ask 49 (ask 147 (ask 4 part4_3838 (leaf 2)) (ask 28 part4_3841 part4_3842)) (ask 63 (ask 168 part4_3843 part4_3844) (ask 175 part4_3845 part4_3846))))

def part4_3848 : Tree :=
  (ask 82 (ask 12 (leaf 7) (ask 54 (leaf 7) (ask 4 (leaf 3) (leaf 2)))) (ask 12 (ask 26 (leaf 7) (leaf 2)) (leaf 2)))

def part4_3849 : Tree :=
  (ask 12 (ask 26 (ask 54 (leaf 7) (leaf 2)) (leaf 2)) (leaf 2))

def part4_3850 : Tree :=
  (ask 26 (leaf 7) (ask 68 (leaf 7) (ask 110 (leaf 7) (ask 4 (leaf 3) (leaf 2)))))

def part4_3851 : Tree :=
  (ask 47 (ask 40 (ask 26 (leaf 7) (ask 68 (leaf 7) part4_310)) (ask 12 (ask 26 (leaf 7) (leaf 2)) (leaf 2))) (ask 175 (ask 4 (leaf 3) (ask 10 (leaf 3) (leaf 2))) (ask 28 (ask 8 (leaf 5) (leaf 3)) (ask 49 (leaf 5) part4_3731))))

def part4_3852 : Tree :=
  (ask 28 (ask 10 (leaf 3) (ask 8 (leaf 5) (ask 4 (leaf 3) (leaf 2)))) (ask 77 (leaf 2) (ask 49 (ask 44 (leaf 5) part4_310) (ask 161 (leaf 5) (leaf 7)))))

def part4_3853 : Tree :=
  (ask 189 (ask 44 (leaf 5) (ask 74 (leaf 5) (ask 4 (leaf 3) (leaf 2)))) (ask 70 (leaf 3) (ask 28 (ask 8 (leaf 5) (leaf 3)) (ask 84 (leaf 5) part4_3731))))

def part4_3854 : Tree :=
  (ask 31 (leaf 5) (leaf 7))

def part4_3855 : Tree :=
  (ask 84 (ask 119 (leaf 5) (leaf 7)) (ask 196 (ask 10 (leaf 7) (ask 31 (leaf 5) (leaf 7))) (leaf 7)))

def part4_3856 : Tree :=
  (ask 28 (ask 98 (leaf 5) (ask 133 (ask 8 (leaf 5) (leaf 3)) (ask 161 (leaf 5) (leaf 7)))) (ask 161 (ask 196 (leaf 5) (ask 10 (leaf 7) part4_3854)) (ask 42 (ask 147 part4_391 (leaf 7)) (ask 63 part4_3687 part4_3855))))

def part4_3857 : Tree :=
  (ask 168 (ask 8 (leaf 5) (ask 23 (leaf 5) (leaf 3))) (ask 63 (ask 8 (leaf 5) (leaf 2)) (ask 161 (leaf 5) (leaf 7))))

def part4_3858 : Tree :=
  (ask 12 (leaf 3) (leaf 2))

def part4_3859 : Tree :=
  (ask 125 (ask 6 (ask 20 (leaf 7) (ask 62 (leaf 7) part4_3858)) (ask 20 (ask 34 (leaf 7) (leaf 2)) (leaf 2))) (ask 105 (ask 6 (leaf 3) (ask 12 (leaf 3) (leaf 2))) (ask 42 (ask 2 (leaf 5) (leaf 3)) (ask 28 (leaf 5) part4_3731))))

def part4_3860 : Tree :=
  (ask 6 (leaf 5) (leaf 7))

def part4_3861 : Tree :=
  (ask 13 (ask 168 (leaf 5) (ask 133 (ask 8 (leaf 5) part4_310) (ask 161 (leaf 5) (leaf 7)))) (ask 161 (ask 196 (leaf 5) (ask 6 (leaf 5) (leaf 7))) (ask 63 (ask 168 part4_286 (leaf 7)) (ask 196 part4_3860 (leaf 7)))))

def part4_3862 : Tree :=
  (ask 196 (leaf 5) (ask 61 (leaf 5) (ask 96 (leaf 5) (leaf 7))))

def part4_3863 : Tree :=
  (ask 96 (ask 196 (leaf 5) (ask 61 (leaf 5) (leaf 7))) (ask 61 (ask 166 (ask 6 (leaf 5) (leaf 3)) (ask 5 (leaf 2) (leaf 7))) (ask 12 (ask 47 (leaf 5) (leaf 7)) (ask 68 part4_1892 (leaf 7)))))

def part4_3864 : Tree :=
  (ask 28 (ask 63 (leaf 5) (leaf 7)) (leaf 7))

def part4_3865 : Tree :=
  (ask 11 (ask 67 (ask 74 (leaf 7) (ask 179 (leaf 7) part4_1068)) (ask 196 (leaf 5) (ask 26 (leaf 5) (leaf 7)))) (ask 49 (ask 28 (leaf 3) (ask 70 (leaf 3) (leaf 7))) (ask 46 (ask 196 part4_1068 (leaf 7)) (ask 12 part4_2558 part4_3864))))

def part4_3866 : Tree :=
  (ask 147 (leaf 5) (leaf 7))

def part4_3867 : Tree :=
  (ask 12 (ask 2 (leaf 5) (leaf 3)) (leaf 7))

def part4_3868 : Tree :=
  (ask 11 (ask 196 (ask 26 (leaf 5) (leaf 7)) (leaf 7)) (ask 18 (ask 63 (ask 98 (leaf 5) (leaf 7)) (leaf 7)) (ask 70 (ask 105 part4_3812 (leaf 7)) (ask 77 part4_3695 (leaf 7)))))

def part4_3869 : Tree :=
  (ask 28 (ask 98 (ask 63 (leaf 5) (ask 133 (leaf 5) (leaf 7))) (ask 112 (ask 82 part4_391 (leaf 7)) (ask 63 part4_3562 (leaf 7)))) (ask 42 (ask 77 (ask 112 (leaf 5) part4_3866) (ask 147 part4_3867 (leaf 7))) (ask 49 (ask 84 part4_3563 (leaf 7)) (ask 4 (leaf 7) part4_3868))))

def part4_3870 : Tree :=
  (ask 19 (ask 5 (ask 77 (ask 40 part4_3848 part4_3849) (ask 152 part4_3850 part4_3851)) (ask 175 (ask 70 part4_1234 part4_3852) (ask 49 part4_3853 part4_3856))) (ask 33 (ask 98 (ask 28 (leaf 5) part4_3857) (ask 27 part4_3859 part4_3861)) (ask 161 (ask 26 part4_3862 part4_3863) (ask 61 part4_3865 part4_3869))))

def part4_3871 : Tree :=
  (ask 38 (leaf 5) (ask 53 (leaf 5) (leaf 3)))

def part4_3872 : Tree :=
  (ask 88 (leaf 5) (ask 6 (leaf 3) (ask 8 (leaf 5) (leaf 2))))

def part4_3873 : Tree :=
  (ask 13 (ask 20 (leaf 7) (ask 8 (leaf 5) (leaf 3))) (leaf 3))

def part4_3874 : Tree :=
  (ask 13 (leaf 5) (ask 63 (ask 43 (leaf 5) (leaf 3)) (leaf 7)))

def part4_3875 : Tree :=
  (ask 38 (leaf 5) (ask 6 (leaf 3) (ask 18 (leaf 5) (leaf 2))))

def part4_3876 : Tree :=
  (ask 30 (ask 6 (leaf 3) (ask 8 (leaf 5) (ask 12 (leaf 3) (leaf 2)))) (ask 18 (ask 8 (leaf 5) (ask 6 (leaf 3) (leaf 2))) (leaf 2)))

def part4_3877 : Tree :=
  (ask 63 (ask 8 (leaf 5) (ask 38 (leaf 5) (ask 6 (leaf 3) (leaf 2)))) (ask 5 (leaf 7) (ask 33 (leaf 5) (leaf 7))))

def part4_3878 : Tree :=
  (ask 189 (leaf 3) (ask 63 (ask 8 (leaf 5) (leaf 3)) (ask 77 (leaf 5) (leaf 7))))

def part4_3879 : Tree :=
  (ask 28 (ask 2 (ask 9 (leaf 7) (leaf 5)) (leaf 5)) (ask 63 (ask 128 (ask 2 (leaf 7) (leaf 5)) (ask 6 (leaf 3) (leaf 2))) (leaf 7)))

def part4_3880 : Tree :=
  (ask 70 (leaf 5) (leaf 7))

def part4_3881 : Tree :=
  (ask 126 (ask 161 (leaf 5) (leaf 7)) (leaf 7))

def part4_3882 : Tree :=
  (ask 147 (ask 63 (leaf 3) (ask 84 (leaf 3) (leaf 7))) (ask 9 (ask 84 (ask 29 (leaf 5) (leaf 3)) (leaf 7)) (ask 28 (ask 58 part4_286 (leaf 7)) (ask 35 part4_3880 part4_3881))))

def part4_3883 : Tree :=
  (ask 98 (ask 28 (ask 8 (leaf 5) (ask 23 (leaf 5) part4_3871)) (ask 203 (ask 58 (leaf 5) part4_3872) (ask 6 part4_3873 part4_3874))) (ask 203 (ask 28 (ask 8 (leaf 5) part4_3875) (ask 105 part4_3876 part4_3877)) (ask 42 (ask 84 (leaf 3) part4_3878) (ask 23 part4_3879 part4_3882))))

def part4_3884 : Tree :=
  (ask 126 (leaf 3) (ask 63 (ask 13 (leaf 5) (leaf 3)) (ask 35 (leaf 5) (ask 77 (leaf 5) (leaf 7)))))

def part4_3885 : Tree :=
  (ask 63 (ask 13 (ask 8 (leaf 5) (leaf 3)) (leaf 3)) (ask 84 (ask 4 (leaf 5) (leaf 3)) (ask 77 (leaf 5) (leaf 7))))

def part4_3886 : Tree :=
  (ask 28 (ask 8 (leaf 5) (ask 23 (leaf 5) (leaf 3))) (ask 84 (leaf 3) (ask 147 (ask 22 (leaf 5) (leaf 3)) (ask 98 (leaf 5) (leaf 7)))))

def part4_3887 : Tree :=
  (ask 77 (ask 112 (leaf 5) (ask 147 (leaf 5) (leaf 7))) (ask 126 (ask 196 (ask 1 (leaf 5) (leaf 2)) (ask 84 (leaf 3) (leaf 7))) (ask 28 (ask 98 (leaf 5) (leaf 7)) (ask 112 part4_3866 (leaf 7)))))

def part4_3888 : Tree :=
  (ask 63 (leaf 5) (ask 27 (ask 6 (leaf 7) (leaf 5)) (leaf 5)))

def part4_3889 : Tree :=
  (ask 203 (ask 27 (ask 6 (leaf 7) (leaf 5)) (leaf 5)) (ask 63 (ask 62 (leaf 7) (ask 8 (leaf 5) (leaf 3))) (leaf 7)))

def part4_3890 : Tree :=
  (ask 63 (ask 20 (leaf 7) (ask 125 (leaf 7) (ask 8 (leaf 5) (leaf 3)))) (leaf 7))

def part4_3891 : Tree :=
  (ask 58 (leaf 5) (ask 6 (leaf 3) (leaf 2)))

def part4_3892 : Tree :=
  (ask 49 (leaf 5) (leaf 7))

def part4_3893 : Tree :=
  (ask 9 (ask 126 (ask 16 (ask 37 (leaf 7) (leaf 3)) (leaf 3)) (ask 142 (leaf 7) (ask 63 part4_3891 part4_3892))) (ask 98 (ask 63 (leaf 5) (ask 203 (leaf 5) (leaf 7))) (ask 30 (ask 105 part4_401 (leaf 7)) (ask 63 part4_3647 part4_3881))))

def part4_3894 : Tree :=
  (ask 84 (leaf 3) (ask 189 (leaf 3) (ask 28 (leaf 5) (ask 105 (leaf 3) (leaf 7)))))

def part4_3895 : Tree :=
  (ask 84 (ask 105 (leaf 3) (ask 189 (ask 4 (leaf 5) (leaf 3)) (leaf 7))) (ask 105 (ask 70 (leaf 5) (ask 126 (leaf 3) (leaf 7))) (ask 77 (ask 112 (leaf 5) (leaf 7)) (ask 126 part4_3731 (leaf 7)))))

def part4_3896 : Tree :=
  (ask 28 (leaf 5) (leaf 3))

def part4_3897 : Tree :=
  (ask 22 (leaf 7) (ask 58 (leaf 5) (leaf 3)))

def part4_3898 : Tree :=
  (ask 84 (leaf 3) (leaf 7))

def part4_3899 : Tree :=
  (ask 105 (ask 10 (leaf 5) (leaf 3)) (leaf 7))

def part4_3900 : Tree :=
  (ask 28 (ask 63 (leaf 5) (leaf 7)) (ask 49 (ask 84 (leaf 5) (leaf 7)) (ask 126 (ask 161 (leaf 5) (leaf 7)) (leaf 7))))

def part4_3901 : Tree :=
  (ask 52 (ask 63 (ask 157 (leaf 7) (ask 10 (leaf 7) part4_3896)) (leaf 7)) (ask 43 (ask 28 (ask 22 part4_705 (leaf 5)) (ask 63 part4_3897 (leaf 7))) (ask 147 (ask 63 (leaf 3) part4_3898) (ask 15 part4_3899 part4_3900))))

def part4_3902 : Tree :=
  (ask 161 (ask 1 (leaf 5) (leaf 3)) (leaf 7))

def part4_3903 : Tree :=
  (ask 35 (ask 105 (leaf 5) (leaf 7)) (leaf 7))

def part4_3904 : Tree :=
  (ask 161 (leaf 5) (ask 196 (leaf 5) (leaf 7)))

def part4_3905 : Tree :=
  (ask 35 (ask 70 (leaf 5) (leaf 7)) (ask 49 (ask 84 (leaf 5) (leaf 7)) (ask 126 (ask 161 (leaf 5) (leaf 7)) (leaf 7))))

def part4_3906 : Tree :=
  (ask 12 (leaf 7) (ask 22 (leaf 7) (ask 32 (leaf 7) (ask 28 part4_3557 part4_3905))))

def part4_3907 : Tree :=
  (ask 24 (ask 49 (ask 84 (leaf 5) (ask 119 (leaf 5) (leaf 7))) (ask 84 (ask 189 part4_360 (leaf 7)) (ask 35 part4_3880 part4_3881))) (ask 20 (ask 70 (ask 35 (leaf 5) part4_3538) (ask 41 part4_3902 part4_3903)) (ask 31 (ask 126 part4_3904 part4_3624) (ask 2 (leaf 7) part4_3906))))

def part4_3908 : Tree :=
  (ask 42 (ask 105 (ask 84 (leaf 3) (ask 189 (leaf 3) part4_3884)) (ask 189 (ask 126 (leaf 3) part4_3885) (ask 63 part4_3886 part4_3887))) (ask 13 (ask 28 (ask 98 part4_3888 part4_3889) (ask 202 part4_3890 part4_3893)) (ask 27 (ask 63 part4_3894 part4_3895) (ask 3 part4_3901 part4_3907))))

def part4_3909 : Tree :=
  (ask 203 (ask 18 (ask 8 (leaf 5) (ask 38 (leaf 5) part4_623)) (ask 8 (ask 28 (leaf 5) (leaf 2)) (leaf 2))) (ask 42 (leaf 3) (ask 192 (ask 17 (leaf 7) (leaf 3)) (ask 8 (leaf 5) (leaf 2)))))

def part4_3910 : Tree :=
  (ask 18 (ask 48 (ask 8 (leaf 5) (ask 6 (leaf 3) (leaf 2))) (leaf 2)) (leaf 2))

def part4_3911 : Tree :=
  (ask 84 (leaf 3) (ask 126 (leaf 3) (ask 10 (leaf 7) (ask 6 (leaf 3) (leaf 2)))))

def part4_3912 : Tree :=
  (ask 192 (ask 84 (ask 10 (ask 17 (leaf 7) (leaf 3)) (leaf 3)) (ask 10 (leaf 7) (ask 52 (leaf 7) part4_623))) (ask 49 (leaf 2) (ask 175 (ask 10 (leaf 5) (leaf 2)) (ask 28 (leaf 5) part4_3898))))

def part4_3913 : Tree :=
  (ask 133 (leaf 5) (ask 10 (ask 17 (leaf 7) (leaf 5)) (leaf 5)))

def part4_3914 : Tree :=
  (ask 87 (ask 80 (leaf 7) (ask 150 (ask 17 (leaf 7) (leaf 3)) (ask 8 (leaf 5) (leaf 2)))) (ask 133 (leaf 5) (ask 203 (leaf 5) (leaf 7))))

def part4_3915 : Tree :=
  (ask 10 (leaf 7) (ask 94 (leaf 7) (ask 147 (ask 22 (leaf 5) part4_623) (ask 98 (leaf 5) (leaf 7)))))

def part4_3916 : Tree :=
  (ask 35 (leaf 2) (leaf 7))

def part4_3917 : Tree :=
  (ask 133 (ask 189 (ask 18 (ask 58 (leaf 5) part4_623) (leaf 2)) (ask 98 (leaf 5) (ask 203 part4_622 (leaf 7)))) (ask 42 (ask 84 (leaf 3) (ask 126 (leaf 3) (leaf 7))) (ask 189 (ask 84 part4_360 part4_3916) (ask 98 part4_3647 part4_3881))))

def part4_3918 : Tree :=
  (ask 52 (leaf 7) (ask 87 (leaf 7) (ask 28 (leaf 5) (ask 35 (leaf 5) (leaf 7)))))

def part4_3919 : Tree :=
  (ask 35 (ask 24 (leaf 7) (ask 94 (leaf 7) (ask 20 (leaf 5) (leaf 2)))) (leaf 7))

def part4_3920 : Tree :=
  (ask 35 (ask 70 (leaf 5) (ask 105 (leaf 5) (leaf 7))) (ask 42 (ask 147 (ask 2 (leaf 5) (leaf 3)) (leaf 7)) (ask 49 (ask 154 part4_1088 (leaf 7)) (ask 70 part4_3538 part4_3881))))

def part4_3921 : Tree :=
  (ask 77 (ask 22 (leaf 5) (ask 52 (leaf 5) (ask 6 (leaf 3) (leaf 2)))) (ask 105 (leaf 3) (ask 112 (leaf 5) (ask 84 (leaf 3) (leaf 7)))))

def part4_3922 : Tree :=
  (ask 175 (ask 35 (leaf 2) (ask 49 (leaf 2) (leaf 7))) (ask 189 (ask 84 (ask 4 (leaf 5) (leaf 3)) (ask 35 (leaf 2) (leaf 7))) (ask 28 (ask 98 (leaf 5) (leaf 7)) (ask 77 part4_3652 part4_3881))))

def part4_3923 : Tree :=
  (ask 100 (ask 49 (ask 2 (leaf 7) (ask 37 (leaf 7) (leaf 5))) (leaf 7)) (ask 154 (ask 49 (leaf 5) (ask 84 (leaf 5) (leaf 7))) (ask 189 (ask 84 part4_360 part4_3916) (ask 28 part4_3687 part4_3881))))

def part4_3924 : Tree :=
  (ask 1 (ask 126 (ask 161 (leaf 5) (leaf 7)) (leaf 7)) (ask 15 (ask 35 (ask 70 (leaf 5) (leaf 7)) (leaf 7)) (ask 42 (ask 77 part4_3652 (leaf 7)) (ask 49 part4_3693 (leaf 7)))))

def part4_3925 : Tree :=
  (ask 23 (ask 28 (ask 98 (leaf 5) (ask 133 (leaf 5) (leaf 7))) (ask 98 (ask 203 part4_59 (leaf 7)) (ask 126 part4_3731 (leaf 7)))) (ask 16 (ask 126 (ask 161 (leaf 5) part4_3700) (ask 161 part4_3700 (leaf 7))) (ask 28 (ask 98 part4_3562 (leaf 7)) (ask 8 (leaf 7) part4_3924))))

def part4_3926 : Tree :=
  (ask 63 (ask 105 (ask 133 (ask 108 part4_3909 part4_3910) (ask 42 part4_3911 part4_3912)) (ask 28 (ask 98 part4_3913 part4_3914) (ask 52 part4_3915 part4_3917))) (ask 10 (ask 38 (ask 17 (leaf 7) part4_3918) (ask 143 part4_3919 part4_3920)) (ask 147 (ask 42 part4_3921 part4_3922) (ask 9 part4_3923 part4_3925))))

def part4_3927 : Tree :=
  (ask 50 (leaf 7) (ask 85 (leaf 7) (ask 28 (leaf 5) (ask 126 (leaf 5) (leaf 7)))))

def part4_3928 : Tree :=
  (ask 161 (ask 22 (leaf 7) (ask 92 (leaf 7) (ask 6 (leaf 5) (leaf 2)))) (leaf 7))

def part4_3929 : Tree :=
  (ask 126 (ask 161 (leaf 5) (ask 196 (leaf 5) (leaf 7))) (ask 10 (ask 70 (ask 15 (leaf 5) (leaf 3)) (leaf 7)) (ask 77 (ask 182 part4_2431 (leaf 7)) (ask 49 part4_3609 part4_3624))))

def part4_3930 : Tree :=
  (ask 196 (leaf 5) (ask 66 (leaf 5) (ask 31 (ask 6 (leaf 5) (leaf 2)) (leaf 7))))

def part4_3931 : Tree :=
  (ask 31 (ask 66 (leaf 5) (leaf 7)) (leaf 7))

def part4_3932 : Tree :=
  (ask 196 (ask 101 (leaf 5) (ask 31 (ask 11 (leaf 5) (leaf 3)) (leaf 7))) (ask 24 (ask 84 (ask 29 (leaf 5) (leaf 3)) (leaf 7)) (ask 35 (ask 70 (leaf 5) (leaf 7)) (ask 42 part4_3666 part4_3931))))

def part4_3933 : Tree :=
  (ask 13 (leaf 7) (ask 6 (leaf 5) (leaf 7)))

def part4_3934 : Tree :=
  (ask 42 (ask 77 (leaf 5) (leaf 7)) (ask 161 (ask 13 (leaf 7) (ask 6 (leaf 5) (leaf 7))) (leaf 7)))

def part4_3935 : Tree :=
  (ask 196 (ask 161 (ask 6 (leaf 5) (ask 36 (leaf 5) part4_310)) (ask 28 (leaf 3) (ask 133 (leaf 3) part4_3933))) (ask 63 (ask 35 (leaf 2) (ask 49 (leaf 2) (leaf 7))) (ask 49 (ask 154 part4_387 part4_3916) (ask 35 part4_3880 part4_3934))))

def part4_3936 : Tree :=
  (ask 49 (ask 84 (leaf 5) (leaf 7)) (leaf 7))

def part4_3937 : Tree :=
  (ask 119 (leaf 5) (ask 154 (leaf 5) (leaf 7)))

def part4_3938 : Tree :=
  (ask 6 (ask 161 (ask 196 (leaf 5) (leaf 7)) (leaf 7)) (ask 20 (ask 35 (ask 70 (leaf 5) (leaf 7)) (leaf 7)) (ask 77 (ask 112 part4_3866 (leaf 7)) (ask 84 part4_3539 (leaf 7)))))

def part4_3939 : Tree :=
  (ask 115 (ask 140 (ask 35 (leaf 5) (ask 70 (leaf 5) (leaf 7))) (ask 157 (ask 112 part4_391 part4_3916) (ask 35 part4_3880 part4_3936))) (ask 42 (ask 77 (ask 112 (leaf 5) part4_3866) (ask 49 part4_3609 part4_3695)) (ask 49 (ask 84 part4_3937 part4_3539) (ask 13 (leaf 7) part4_3938))))

def part4_3940 : Tree :=
  (ask 105 (leaf 5) (ask 140 (leaf 5) (ask 175 (leaf 5) (leaf 7))))

def part4_3941 : Tree :=
  (ask 140 (ask 105 (leaf 5) (ask 175 (leaf 5) (leaf 7))) (ask 24 (ask 84 (ask 29 (leaf 5) (leaf 3)) (leaf 7)) (ask 42 (ask 77 (leaf 5) (leaf 7)) (ask 105 part4_2045 (leaf 7)))))

def part4_3942 : Tree :=
  (ask 175 (ask 140 (leaf 5) (ask 35 (ask 10 (leaf 5) (leaf 2)) (ask 42 (leaf 3) (leaf 7)))) (ask 63 (ask 42 (leaf 3) (ask 84 (leaf 3) (leaf 7))) (ask 42 (ask 147 part4_1443 (leaf 7)) (ask 35 part4_3538 part4_3936))))

def part4_3943 : Tree :=
  (ask 24 (ask 4 (leaf 5) (leaf 3)) (leaf 7))

def part4_3944 : Tree :=
  (ask 22 (ask 42 (ask 77 (leaf 5) (leaf 7)) (leaf 7)) (ask 29 (ask 49 (ask 119 (leaf 5) (leaf 7)) (leaf 7)) (ask 35 (ask 105 part4_3812 (leaf 7)) (ask 126 part4_3624 (leaf 7)))))

def part4_3945 : Tree :=
  (ask 17 (ask 112 (ask 42 (leaf 5) (ask 77 (leaf 5) (leaf 7))) (ask 59 (ask 119 part4_360 (leaf 7)) (ask 42 part4_3666 (leaf 7)))) (ask 84 (ask 49 (ask 119 (leaf 5) part4_3602) (ask 189 part4_3943 (leaf 7))) (ask 28 (ask 63 part4_3687 (leaf 7)) (ask 8 (leaf 7) part4_3944))))

def part4_3946 : Tree :=
  (ask 112 (ask 77 (leaf 5) (ask 147 (leaf 5) (ask 182 (leaf 5) (leaf 7)))) (ask 22 (ask 77 (leaf 5) (ask 147 (leaf 5) (leaf 7))) (ask 77 (ask 182 part4_633 (leaf 7)) (ask 49 part4_3609 (leaf 7)))))

def part4_3947 : Tree :=
  (ask 134 (ask 9 (leaf 5) (leaf 3)) (leaf 7))

def part4_3948 : Tree :=
  (ask 92 (ask 12 (leaf 5) (leaf 3)) (leaf 7))

def part4_3949 : Tree :=
  (ask 147 (ask 182 (leaf 5) (leaf 7)) (leaf 7))

def part4_3950 : Tree :=
  (ask 6 (ask 126 (ask 161 (leaf 5) (leaf 7)) (leaf 7)) (ask 20 (ask 35 (ask 70 (leaf 5) (leaf 7)) (leaf 7)) (ask 49 (ask 84 part4_3563 (leaf 7)) (ask 112 part4_3949 (leaf 7)))))

def part4_3951 : Tree :=
  (ask 29 (ask 92 (ask 35 (leaf 3) (ask 77 part4_2431 part4_3892)) (ask 84 (ask 49 (leaf 5) part4_3563) (ask 119 part4_3947 (leaf 7)))) (ask 77 (ask 147 (ask 112 (leaf 5) part4_3728) (ask 182 part4_3948 (leaf 7))) (ask 28 (ask 63 part4_3687 (leaf 7)) (ask 13 (leaf 7) part4_3950))))

def part4_3952 : Tree :=
  (ask 189 (ask 4 (leaf 5) (leaf 3)) (leaf 7))

def part4_3953 : Tree :=
  (ask 35 (leaf 5) (leaf 7))

def part4_3954 : Tree :=
  (ask 42 (ask 77 (leaf 5) (leaf 7)) (ask 84 (ask 119 (leaf 5) (leaf 7)) (ask 126 (ask 161 (leaf 5) (leaf 7)) (leaf 7))))

def part4_3955 : Tree :=
  (ask 18 (leaf 7) (ask 23 (leaf 7) (ask 33 (leaf 7) (ask 10 part4_3953 part4_3954))))

def part4_3956 : Tree :=
  (ask 49 (ask 84 (ask 119 (leaf 5) (ask 154 (leaf 5) part4_3623)) (ask 119 (ask 154 (leaf 5) part4_3623) (ask 154 part4_3623 (leaf 7)))) (ask 129 (ask 154 (ask 84 (leaf 5) part4_3563) (ask 84 part4_3952 (leaf 7))) (ask 8 (ask 28 part4_3557 (leaf 7)) (ask 13 (leaf 7) part4_3955))))

def part4_3957 : Tree :=
  (ask 203 (ask 18 (leaf 5) (leaf 3)) (leaf 7))

def part4_3958 : Tree :=
  (ask 12 (leaf 7) (ask 27 (leaf 7) (ask 32 (leaf 7) (ask 28 part4_3557 part4_3905))))

def part4_3959 : Tree :=
  (ask 70 (leaf 5) (ask 105 (leaf 5) (leaf 7)))

def part4_3960 : Tree :=
  (ask 70 (ask 175 (ask 5 (leaf 5) (leaf 3)) (leaf 7)) (leaf 7))

def part4_3961 : Tree :=
  (ask 42 (ask 77 (leaf 5) (leaf 7)) (ask 49 (ask 84 (leaf 5) (leaf 7)) (ask 126 (ask 161 (leaf 5) (leaf 7)) (leaf 7))))

def part4_3962 : Tree :=
  (ask 18 (leaf 7) (ask 23 (leaf 7) (ask 33 (leaf 7) (ask 35 part4_3880 part4_3961))))

def part4_3963 : Tree :=
  (ask 42 (ask 52 (leaf 5) (ask 87 (leaf 5) (leaf 7))) (ask 77 (ask 112 (leaf 5) (leaf 7)) (leaf 7)))

def part4_3964 : Tree :=
  (ask 42 (ask 52 (ask 77 (leaf 5) (leaf 7)) (leaf 7)) (ask 49 (ask 84 (ask 59 (leaf 5) (leaf 7)) (leaf 7)) (ask 126 (ask 161 part4_3700 (leaf 7)) (leaf 7))))

def part4_3965 : Tree :=
  (ask 59 (leaf 5) (leaf 7))

def part4_3966 : Tree :=
  (ask 29 (ask 59 (ask 84 (leaf 5) (ask 119 (leaf 5) (leaf 7))) (ask 94 (ask 84 (leaf 5) (leaf 7)) (leaf 7))) (ask 36 (ask 31 (ask 71 (leaf 5) (leaf 7)) (leaf 7)) (ask 64 (ask 99 part4_3965 (leaf 7)) (leaf 7))))

def part4_3967 : Tree :=
  (ask 38 (leaf 5) (leaf 7))

def part4_3968 : Tree :=
  (ask 196 (ask 31 (leaf 5) (leaf 7)) (leaf 7))

def part4_3969 : Tree :=
  (ask 2 (ask 42 (ask 77 (ask 112 part4_163 (leaf 7)) (leaf 7)) (leaf 7)) (ask 5 (ask 35 (ask 70 part4_46 (leaf 7)) (leaf 7)) (ask 84 (ask 119 part4_3602 (leaf 7)) (ask 161 part4_3968 (leaf 7)))))

def part4_3970 : Tree :=
  (ask 126 (ask 161 (ask 31 (ask 36 (leaf 5) part4_2212) (ask 66 part4_3290 (leaf 7))) (ask 196 (ask 31 part4_3290 (leaf 7)) (leaf 7))) (ask 28 (ask 63 (ask 98 part4_3967 (leaf 7)) (leaf 7)) (ask 13 (leaf 7) (ask 18 (leaf 7) part4_3969))))

def part4_3971 : Tree :=
  (ask 8 (ask 113 (ask 63 (ask 28 (leaf 5) part4_3687) (ask 98 part4_3957 (leaf 7))) (ask 22 (ask 42 part4_3666 (leaf 7)) (ask 2 (leaf 7) part4_3958))) (ask 10 (ask 115 (ask 35 part4_3959 part4_3960) (ask 13 (leaf 7) part4_3962)) (ask 22 (ask 57 part4_3963 part4_3964) (ask 49 part4_3966 part4_3970))))

def part4_3972 : Tree :=
  (ask 1 (ask 8 (ask 78 (ask 15 (leaf 7) part4_3927) (ask 183 part4_3928 part4_3929)) (ask 126 (ask 161 part4_3930 part4_3932) (ask 31 part4_3935 part4_3939))) (ask 15 (ask 70 (ask 35 part4_3940 part4_3941) (ask 45 part4_3942 part4_3945)) (ask 17 (ask 42 part4_3946 part4_3951) (ask 24 part4_3956 part4_3971))))

def part4_3973 : Tree :=
  (ask 56 (ask 196 (ask 2 (ask 9 part4_3744 part4_3753) (ask 86 part4_3759 part4_3769)) (ask 91 (ask 126 part4_3777 part4_3787) (ask 63 part4_3797 part4_3816))) (ask 91 (ask 126 (ask 161 part4_3825 part4_3837) (ask 35 part4_3847 part4_3870)) (ask 168 (ask 133 part4_3883 part4_3908) (ask 3 part4_3926 part4_3972))))

def part4_3974 : Tree :=
  (ask 9 (ask 30 (ask 37 (ask 51 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5)) (ask 3 (leaf 5) (ask 1 (leaf 3) (leaf 2))))

def part4_3975 : Tree :=
  (ask 23 (leaf 5) (ask 33 (leaf 5) (leaf 2)))

def part4_3976 : Tree :=
  (ask 13 (leaf 5) (ask 33 (leaf 5) (ask 43 (leaf 5) (leaf 2))))

def part4_3977 : Tree :=
  (ask 8 (leaf 5) (ask 38 (leaf 5) (ask 53 (leaf 5) (leaf 3))))

def part4_3978 : Tree :=
  (ask 163 (leaf 5) (ask 93 (ask 8 (leaf 5) (leaf 3)) (leaf 7)))

def part4_3979 : Tree :=
  (ask 2 (ask 44 (ask 16 (ask 205 part4_3974 part4_3533) (ask 13 (leaf 5) part4_1849)) (ask 3 (leaf 5) (ask 13 (leaf 5) part4_3975))) (ask 23 (leaf 5) (ask 128 (ask 3 (leaf 5) part4_3976) (ask 58 part4_3977 part4_3978))))

def part4_3980 : Tree :=
  (ask 33 (leaf 5) (ask 48 (leaf 5) (ask 78 (leaf 5) (leaf 3))))

def part4_3981 : Tree :=
  (ask 3 (leaf 5) (ask 33 (leaf 5) (ask 78 (leaf 5) (leaf 3))))

def part4_3982 : Tree :=
  (ask 78 (ask 3 (leaf 5) (ask 33 (leaf 5) (leaf 3))) (ask 3 (ask 108 (leaf 5) (ask 2 (leaf 3) (leaf 2))) (leaf 3)))

def part4_3983 : Tree :=
  (ask 10 (ask 29 (leaf 7) (ask 8 (leaf 5) (leaf 3))) (leaf 5))

def part4_3984 : Tree :=
  (ask 78 (ask 15 (leaf 7) (ask 18 (leaf 5) (leaf 3))) (leaf 3))

def part4_3985 : Tree :=
  (ask 183 (leaf 5) (ask 43 (ask 3 (leaf 5) (leaf 3)) (leaf 7)))

def part4_3986 : Tree :=
  (ask 44 (ask 10 (leaf 7) (ask 13 (leaf 5) (leaf 3))) (leaf 5))

def part4_3987 : Tree :=
  (ask 93 (ask 9 (leaf 7) (ask 18 (leaf 5) (leaf 3))) (leaf 3))

def part4_3988 : Tree :=
  (ask 198 (leaf 5) (ask 23 (ask 3 (leaf 5) (leaf 3)) (leaf 7)))

def part4_3989 : Tree :=
  (ask 1 (ask 15 (leaf 7) (leaf 5)) (ask 8 (leaf 5) (ask 43 (leaf 5) (leaf 7))))

def part4_3990 : Tree :=
  (ask 175 (ask 15 (leaf 5) (leaf 3)) (ask 42 (leaf 2) (leaf 7)))

def part4_3991 : Tree :=
  (ask 56 (ask 161 (ask 6 (leaf 5) (leaf 3)) (leaf 7)) (ask 42 (ask 77 (leaf 5) (leaf 7)) (ask 49 (ask 84 (leaf 5) (leaf 7)) (ask 38 part4_2327 (leaf 7)))))

def part4_3992 : Tree :=
  (ask 133 (ask 203 (ask 18 (ask 3 (leaf 5) part4_3980) (ask 48 part4_3981 part4_3982)) (ask 1 (ask 3 part4_3983 part4_3984) (ask 78 (leaf 5) part4_3985))) (ask 203 (ask 2 (ask 3 part4_3986 part4_3987) (ask 93 (leaf 5) part4_3988)) (ask 3 (ask 10 part4_670 part4_3989) (ask 10 part4_3990 part4_3991))))

def part4_3993 : Tree :=
  (ask 68 (leaf 5) (ask 4 (leaf 3) (ask 18 (leaf 5) (leaf 2))))

def part4_3994 : Tree :=
  (ask 20 (leaf 7) (ask 8 (leaf 5) (leaf 3)))

def part4_3995 : Tree :=
  (ask 48 (leaf 5) (ask 83 (leaf 5) (leaf 7)))

def part4_3996 : Tree :=
  (ask 22 (ask 15 (ask 29 (leaf 7) (leaf 3)) (ask 23 (leaf 5) (leaf 3))) (leaf 5))

def part4_3997 : Tree :=
  (ask 113 (leaf 5) (ask 2 (leaf 7) (ask 38 (leaf 5) (leaf 3))))

def part4_3998 : Tree :=
  (ask 49 (leaf 3) (ask 43 (ask 38 (leaf 5) (leaf 3)) (ask 42 (leaf 3) (leaf 7))))

def part4_3999 : Tree :=
  (ask 29 (leaf 7) (ask 99 (ask 50 (leaf 7) (leaf 3)) (ask 3 (leaf 5) (leaf 2))))

def part4_4000 : Tree :=
  (ask 2 (ask 16 (leaf 7) (leaf 5)) (ask 23 (leaf 5) (ask 58 (leaf 5) (leaf 7))))

def part4_4001 : Tree :=
  (ask 84 (leaf 3) (ask 147 (ask 2 (leaf 5) (leaf 3)) (leaf 7)))

def part4_4002 : Tree :=
  (ask 78 (leaf 5) (leaf 7))

def part4_4003 : Tree :=
  (ask 1 (ask 91 (ask 11 (leaf 5) (leaf 3)) (leaf 7)) (ask 84 (ask 189 (ask 29 (leaf 5) (leaf 3)) (leaf 7)) (ask 35 (ask 70 (leaf 5) (leaf 7)) (ask 43 part4_4002 (leaf 7)))))

def part4_4004 : Tree :=
  (ask 203 (ask 133 (ask 8 (leaf 5) (ask 38 (leaf 5) part4_3993)) (ask 6 (ask 27 part4_3994 (leaf 5)) (ask 13 (leaf 5) part4_3995))) (ask 133 (ask 8 (ask 1 part4_3996 (leaf 5)) (ask 23 part4_3997 part4_3998)) (ask 8 (ask 36 part4_3999 part4_4000) (ask 42 part4_4001 part4_4003))))

def part4_4005 : Tree :=
  (ask 70 (leaf 3) (ask 190 (ask 15 (leaf 7) (leaf 3)) (ask 8 (leaf 5) (leaf 2))))

def part4_4006 : Tree :=
  (ask 58 (ask 18 (leaf 5) (ask 48 (leaf 5) (ask 4 (leaf 3) (leaf 2)))) (ask 8 (ask 18 (leaf 5) (leaf 2)) (leaf 2)))

def part4_4007 : Tree :=
  (ask 8 (leaf 5) (ask 148 (ask 3 (leaf 5) (leaf 3)) (ask 15 (leaf 2) (leaf 7))))

def part4_4008 : Tree :=
  (ask 11 (leaf 7) (ask 46 (leaf 7) (leaf 5)))

def part4_4009 : Tree :=
  (ask 1 (ask 29 (leaf 7) (leaf 5)) (ask 8 (leaf 5) (ask 43 (leaf 5) (leaf 7))))

def part4_4010 : Tree :=
  (ask 56 (ask 6 (leaf 5) (leaf 3)) (ask 35 (leaf 2) (leaf 7)))

def part4_4011 : Tree :=
  (ask 49 (ask 154 (ask 9 (leaf 5) (leaf 3)) (leaf 7)) (ask 35 (ask 70 (leaf 5) (leaf 7)) (ask 42 (ask 77 (leaf 5) (leaf 7)) (ask 53 part4_1343 (leaf 7)))))

def part4_4012 : Tree :=
  (ask 196 (leaf 3) (ask 154 (ask 29 (leaf 5) (leaf 3)) (ask 35 (leaf 5) (leaf 7))))

def part4_4013 : Tree :=
  (ask 35 (ask 19 (ask 12 (leaf 7) (leaf 5)) (leaf 5)) (ask 175 (ask 89 (leaf 7) (ask 20 (leaf 5) (leaf 3))) (leaf 7)))

def part4_4014 : Tree :=
  (ask 133 (ask 33 (leaf 5) (leaf 7)) (leaf 7))

def part4_4015 : Tree :=
  (ask 154 (ask 91 (leaf 3) (ask 112 (leaf 3) (leaf 7))) (ask 40 (ask 175 (ask 20 (leaf 5) (leaf 3)) (leaf 7)) (ask 42 (ask 77 (leaf 5) (leaf 7)) (ask 56 part4_3553 part4_4014))))

def part4_4016 : Tree :=
  (ask 91 (ask 8 (leaf 7) (ask 113 (leaf 7) (ask 11 (leaf 5) (leaf 3)))) (leaf 7))

def part4_4017 : Tree :=
  (ask 133 (ask 5 (leaf 7) (ask 33 (leaf 5) (leaf 7))) (leaf 7))

def part4_4018 : Tree :=
  (ask 196 (ask 56 (ask 11 (leaf 5) (ask 26 (leaf 5) (leaf 3))) (ask 175 (leaf 3) (ask 91 part4_314 (leaf 7)))) (ask 49 (ask 154 (ask 29 (leaf 5) (leaf 3)) (ask 35 (leaf 2) (leaf 7))) (ask 42 (ask 77 (leaf 5) (leaf 7)) (ask 56 part4_3553 part4_4017))))

def part4_4019 : Tree :=
  (ask 2 (leaf 7) (ask 23 (leaf 5) (leaf 7)))

def part4_4020 : Tree :=
  (ask 77 (ask 42 (leaf 5) (ask 112 (leaf 5) (leaf 7))) (ask 49 (ask 154 (ask 29 (leaf 5) (leaf 3)) (leaf 7)) (ask 42 (ask 112 (leaf 5) (leaf 7)) (ask 133 part4_4019 (leaf 7)))))

def part4_4021 : Tree :=
  (ask 8 (ask 33 (leaf 5) (leaf 7)) (leaf 7))

def part4_4022 : Tree :=
  (ask 12 (ask 42 (ask 77 (leaf 5) (leaf 7)) (leaf 7)) (ask 19 (ask 84 (ask 119 (leaf 5) (leaf 7)) (leaf 7)) (ask 56 (ask 91 part4_3651 (leaf 7)) (ask 133 part4_4021 (leaf 7)))))

def part4_4023 : Tree :=
  (ask 78 (ask 133 (ask 8 (leaf 5) (ask 43 (leaf 5) (leaf 7))) (ask 99 (ask 84 part4_360 (leaf 7)) (ask 8 part4_3287 (leaf 7)))) (ask 49 (ask 84 (ask 119 (leaf 5) part4_3602) (ask 119 part4_3602 (leaf 7))) (ask 35 (ask 105 part4_3812 (leaf 7)) (ask 5 (leaf 7) part4_4022))))

def part4_4024 : Tree :=
  (ask 203 (ask 133 (ask 1 (ask 22 part4_4005 part4_4006) (ask 78 (leaf 5) part4_4007)) (ask 18 (ask 4 part4_4008 part4_4009) (ask 11 part4_4010 part4_4011))) (ask 70 (ask 49 (ask 91 (leaf 3) part4_4012) (ask 5 part4_4013 part4_4015)) (ask 1 (ask 50 part4_4016 part4_4018) (ask 22 part4_4020 part4_4023))))

def part4_4025 : Tree :=
  (ask 18 (leaf 5) (ask 48 (leaf 5) (ask 78 (leaf 5) (leaf 3))))

def part4_4026 : Tree :=
  (ask 93 (ask 18 (leaf 5) (ask 48 (leaf 5) (leaf 3))) (ask 18 (ask 123 (leaf 5) (ask 1 (leaf 3) (leaf 2))) (leaf 3)))

def part4_4027 : Tree :=
  (ask 91 (leaf 3) (ask 151 (ask 18 (leaf 7) (leaf 3)) (ask 3 (leaf 5) (leaf 2))))

def part4_4028 : Tree :=
  (ask 13 (ask 3 (leaf 5) (ask 33 (leaf 5) (ask 1 (leaf 3) (leaf 2)))) (ask 3 (ask 23 (leaf 5) (leaf 2)) (leaf 2)))

def part4_4029 : Tree :=
  (ask 53 (leaf 5) (ask 193 (ask 3 (leaf 5) (leaf 3)) (ask 18 (leaf 2) (leaf 7))))

def part4_4030 : Tree :=
  (ask 3 (ask 18 (leaf 5) (ask 33 (leaf 5) (leaf 3))) (ask 18 (ask 33 (leaf 5) (leaf 3)) (leaf 3)))

def part4_4031 : Tree :=
  (ask 8 (leaf 5) (leaf 7))

def part4_4032 : Tree :=
  (ask 91 (leaf 3) (ask 175 (ask 15 (leaf 5) (leaf 3)) (ask 56 (leaf 2) (ask 1 (leaf 7) part4_4031))))

def part4_4033 : Tree :=
  (ask 3 (ask 17 (ask 12 (ask 10 (leaf 7) (leaf 5)) (ask 18 (leaf 5) (leaf 3))) (leaf 5)) (ask 33 (ask 12 (leaf 7) (ask 18 (leaf 5) (leaf 3))) (leaf 3)))

def part4_4034 : Tree :=
  (ask 33 (leaf 5) (ask 138 (leaf 5) (ask 68 (ask 3 (leaf 5) (leaf 3)) (ask 19 (leaf 3) (leaf 7)))))

def part4_4035 : Tree :=
  (ask 31 (ask 45 (leaf 7) (ask 150 (leaf 7) (ask 18 (leaf 5) (leaf 3)))) (ask 2 (ask 16 (leaf 7) (leaf 5)) (ask 23 (leaf 5) (ask 58 (leaf 5) (leaf 7)))))

def part4_4036 : Tree :=
  (ask 175 (ask 49 (leaf 3) (ask 91 (leaf 3) (leaf 7))) (ask 17 (ask 77 (ask 12 (leaf 5) (leaf 3)) (leaf 7)) (ask 49 (ask 154 part4_387 (leaf 7)) (ask 56 part4_3553 part4_2311))))

def part4_4037 : Tree :=
  (ask 168 (ask 203 (ask 3 (ask 18 (leaf 5) part4_3980) (ask 33 part4_4025 part4_4026)) (ask 4 (ask 25 part4_4027 part4_4028) (ask 123 (leaf 5) part4_4029))) (ask 70 (ask 49 (ask 3 part4_3422 (leaf 3)) (ask 203 part4_4030 part4_4032)) (ask 203 (ask 5 part4_4033 part4_4034) (ask 3 part4_4035 part4_4036))))

def part4_4038 : Tree :=
  (ask 112 (leaf 3) (ask 154 (ask 9 (leaf 5) (leaf 3)) (ask 35 (leaf 5) (ask 168 (leaf 5) (leaf 7)))))

def part4_4039 : Tree :=
  (ask 196 (leaf 3) (ask 154 (ask 9 (leaf 5) (leaf 3)) (ask 203 (ask 8 (leaf 5) (leaf 2)) (leaf 7))))

def part4_4040 : Tree :=
  (ask 112 (leaf 3) (leaf 7))

def part4_4041 : Tree :=
  (ask 84 (ask 9 (leaf 5) (ask 24 (leaf 5) (leaf 3))) (ask 91 (leaf 3) (ask 168 (leaf 5) (ask 189 (leaf 5) part4_4040))))

def part4_4042 : Tree :=
  (ask 203 (ask 5 (leaf 7) (ask 33 (leaf 5) (leaf 7))) (leaf 7))

def part4_4043 : Tree :=
  (ask 168 (ask 203 (leaf 5) (ask 5 (leaf 7) (ask 33 (leaf 5) (leaf 7)))) (ask 91 (ask 196 (ask 6 (leaf 5) (leaf 3)) (leaf 7)) (ask 42 (ask 77 (leaf 5) (leaf 7)) (ask 84 part4_3563 part4_4042))))

def part4_4044 : Tree :=
  (ask 4 (ask 11 (ask 25 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5))

def part4_4045 : Tree :=
  (ask 25 (ask 39 (leaf 7) (ask 144 (leaf 7) (ask 3 (leaf 5) (leaf 3)))) (ask 1 (ask 15 (leaf 7) (leaf 5)) (ask 8 (leaf 5) (ask 43 (leaf 5) (leaf 7)))))

def part4_4046 : Tree :=
  (ask 11 (leaf 7) (ask 116 (leaf 7) (ask 168 (leaf 5) (ask 70 (leaf 3) (leaf 7)))))

def part4_4047 : Tree :=
  (ask 3 (ask 38 (leaf 5) (leaf 7)) (leaf 7))

def part4_4048 : Tree :=
  (ask 10 (ask 91 (ask 17 (ask 38 (leaf 7) (leaf 3)) (leaf 3)) (ask 59 (leaf 7) (ask 70 part4_1735 part4_3703))) (ask 168 (ask 3 (leaf 5) (ask 38 (leaf 5) (leaf 7))) (ask 31 (ask 91 part4_314 (leaf 7)) (ask 42 part4_3666 part4_4047))))

def part4_4049 : Tree :=
  (ask 91 (leaf 3) (ask 196 (leaf 3) (ask 175 (ask 15 (leaf 5) (leaf 3)) (leaf 7))))

def part4_4050 : Tree :=
  (ask 175 (ask 91 (leaf 3) (ask 112 (leaf 3) (leaf 7))) (ask 91 (ask 196 (ask 6 (leaf 5) (leaf 3)) (leaf 7)) (ask 42 (ask 77 (leaf 5) (leaf 7)) (ask 84 part4_3563 part4_3732))))

def part4_4051 : Tree :=
  (ask 69 (leaf 7) (ask 36 (leaf 5) (leaf 3)))

def part4_4052 : Tree :=
  (ask 35 (ask 70 (leaf 5) (leaf 7)) (ask 42 (ask 77 (leaf 5) (leaf 7)) (ask 56 (ask 91 (leaf 5) (leaf 7)) (leaf 7))))

def part4_4053 : Tree :=
  (ask 99 (ask 91 (ask 204 (leaf 7) (ask 15 (leaf 7) part4_211)) (leaf 7)) (ask 6 (ask 126 (ask 34 part4_1504 (leaf 5)) (ask 91 part4_4051 (leaf 7))) (ask 154 (ask 70 (leaf 3) part4_3702) (ask 13 part4_3210 part4_4052))))

def part4_4054 : Tree :=
  (ask 203 (ask 53 (leaf 5) (leaf 7)) (leaf 7))

def part4_4055 : Tree :=
  (ask 70 (ask 15 (leaf 5) (leaf 3)) (leaf 7))

def part4_4056 : Tree :=
  (ask 70 (ask 105 (leaf 5) (leaf 7)) (leaf 7))

def part4_4057 : Tree :=
  (ask 42 (ask 77 (leaf 5) (leaf 7)) (ask 56 (ask 91 (leaf 5) (leaf 7)) (ask 168 (ask 203 (leaf 5) (leaf 7)) (leaf 7))))

def part4_4058 : Tree :=
  (ask 19 (leaf 7) (ask 24 (leaf 7) (ask 34 (leaf 7) (ask 35 part4_3880 part4_4057))))

def part4_4059 : Tree :=
  (ask 8 (ask 168 (ask 203 (leaf 5) (ask 53 (leaf 5) (leaf 7))) (ask 35 (ask 140 part4_508 (leaf 7)) (ask 42 part4_3666 part4_4054))) (ask 22 (ask 42 (ask 77 (leaf 5) part4_3652) (ask 85 part4_4055 part4_3707)) (ask 25 (ask 35 part4_3959 part4_4056) (ask 9 (leaf 7) part4_4058))))

def part4_4060 : Tree :=
  (ask 49 (ask 70 (ask 91 (leaf 3) (ask 196 (leaf 3) part4_4038)) (ask 175 (ask 112 (leaf 3) part4_4039) (ask 154 part4_4041 part4_4043))) (ask 18 (ask 203 (ask 168 part4_4044 part4_4045) (ask 179 part4_4046 part4_4048)) (ask 4 (ask 70 part4_4049 part4_4050) (ask 1 part4_4053 part4_4059))))

def part4_4061 : Tree :=
  (ask 42 (ask 17 (ask 27 (leaf 5) (ask 57 (leaf 5) part4_784)) (ask 27 (ask 37 (leaf 5) (leaf 2)) (leaf 2))) (ask 35 (leaf 3) (ask 65 (ask 9 (leaf 7) (leaf 3)) (ask 17 (leaf 5) (leaf 2)))))

def part4_4062 : Tree :=
  (ask 5 (leaf 3) (ask 35 (leaf 3) (ask 27 (leaf 5) (ask 11 (leaf 3) (leaf 2)))))

def part4_4063 : Tree :=
  (ask 23 (ask 65 (ask 9 (leaf 7) (ask 5 (leaf 3) (leaf 2))) (leaf 2)) (leaf 2))

def part4_4064 : Tree :=
  (ask 17 (leaf 5) (leaf 2))

def part4_4065 : Tree :=
  (ask 114 (ask 23 (ask 9 (leaf 7) (ask 51 (leaf 7) part4_784)) (ask 9 (ask 37 (leaf 7) (leaf 2)) (leaf 2))) (ask 119 (leaf 3) (ask 161 (ask 6 (leaf 5) (leaf 3)) (ask 42 part4_4064 (leaf 7)))))

def part4_4066 : Tree :=
  (ask 42 (leaf 5) (ask 112 (leaf 5) (ask 51 (leaf 7) (ask 12 (leaf 5) (leaf 3)))))

def part4_4067 : Tree :=
  (ask 30 (ask 51 (leaf 7) (ask 121 (leaf 7) (ask 17 (leaf 5) (leaf 2)))) (ask 42 (leaf 5) (ask 112 (leaf 5) (leaf 7))))

def part4_4068 : Tree :=
  (ask 51 (leaf 7) (ask 93 (leaf 7) (ask 112 (ask 27 (leaf 5) part4_479) (ask 119 part4_387 (leaf 7)))))

def part4_4069 : Tree :=
  (ask 42 (leaf 2) (leaf 7))

def part4_4070 : Tree :=
  (ask 42 (ask 112 (leaf 5) (leaf 7)) (leaf 7))

def part4_4071 : Tree :=
  (ask 77 (ask 42 (ask 27 (leaf 5) (ask 57 (leaf 5) part4_784)) (ask 119 (leaf 3) (ask 112 (leaf 5) part4_3622))) (ask 84 (ask 42 (leaf 2) (ask 70 (leaf 2) (leaf 7))) (ask 98 (ask 203 part4_220 part4_4069) (ask 35 part4_3880 part4_4070))))

def part4_4072 : Tree :=
  (ask 58 (leaf 7) (ask 93 (leaf 7) (ask 49 (leaf 5) (ask 56 (leaf 5) (leaf 7)))))

def part4_4073 : Tree :=
  (ask 84 (ask 23 (leaf 7) (ask 93 (leaf 7) (ask 19 (leaf 5) (leaf 2)))) (leaf 7))

def part4_4074 : Tree :=
  (ask 98 (ask 168 (leaf 5) (leaf 7)) (leaf 7))

def part4_4075 : Tree :=
  (ask 84 (ask 49 (leaf 5) (ask 119 (leaf 5) (leaf 7))) (ask 35 (ask 140 (ask 15 (leaf 5) (leaf 3)) (leaf 7)) (ask 49 (ask 154 part4_2847 (leaf 7)) (ask 42 part4_3666 part4_4074))))

def part4_4076 : Tree :=
  (ask 3 (leaf 5) (leaf 2))

def part4_4077 : Tree :=
  (ask 56 (ask 203 (ask 29 (leaf 3) (ask 3 (leaf 5) part4_784)) (ask 29 (ask 15 (leaf 7) part4_784) (leaf 2))) (ask 50 (ask 99 (leaf 7) (ask 29 part4_834 part4_4076)) (ask 168 (leaf 5) (ask 203 (leaf 5) (leaf 7)))))

def part4_4078 : Tree :=
  (ask 99 (leaf 7) (ask 56 (ask 161 (ask 6 (leaf 5) (leaf 3)) (ask 42 (leaf 2) (leaf 7))) (ask 70 (ask 175 part4_508 (leaf 7)) (ask 42 part4_3666 part4_3732))))

def part4_4079 : Tree :=
  (ask 42 (ask 147 (leaf 5) (ask 154 (ask 1 (leaf 3) (leaf 2)) (ask 77 (leaf 5) (leaf 7)))) (ask 49 (ask 70 (leaf 3) (ask 91 (leaf 3) (leaf 7))) (ask 70 (ask 175 part4_508 (leaf 7)) (ask 56 part4_3553 part4_3707))))

def part4_4080 : Tree :=
  (ask 50 (ask 15 (leaf 5) (leaf 3)) (leaf 7))

def part4_4081 : Tree :=
  (ask 5 (ask 70 (ask 105 (leaf 5) (leaf 7)) (leaf 7)) (ask 19 (ask 49 (ask 84 (leaf 5) (leaf 7)) (leaf 7)) (ask 56 (ask 91 part4_3651 (leaf 7)) (ask 98 part4_3732 (leaf 7)))))

def part4_4082 : Tree :=
  (ask 1 (ask 126 (ask 56 (leaf 5) (ask 91 (leaf 5) (leaf 7))) (ask 85 (ask 70 part4_508 (leaf 7)) (ask 56 part4_3553 (leaf 7)))) (ask 35 (ask 105 (ask 70 (leaf 5) part4_3812) (ask 140 part4_4080 (leaf 7))) (ask 42 (ask 77 part4_3652 (leaf 7)) (ask 12 (leaf 7) part4_4081))))

def part4_4083 : Tree :=
  (ask 182 (ask 56 (ask 77 (ask 72 part4_4061 part4_4062) (ask 84 part4_4063 part4_4065)) (ask 147 (ask 77 part4_4066 part4_4067) (ask 79 part4_4068 part4_4071))) (ask 9 (ask 51 (ask 23 (leaf 7) part4_4072) (ask 156 part4_4073 part4_4075)) (ask 8 (ask 98 part4_4077 part4_4078) (ask 22 part4_4079 part4_4082))))

def part4_4084 : Tree :=
  (ask 123 (leaf 7) (ask 9 (leaf 5) (leaf 3)))

def part4_4085 : Tree :=
  (ask 39 (leaf 7) (leaf 3))

def part4_4086 : Tree :=
  (ask 184 (ask 84 (ask 189 (leaf 5) (ask 39 part4_9 part4_479)) (ask 179 (ask 18 (leaf 7) part4_4084) (ask 18 part4_4085 (leaf 3)))) (ask 18 (leaf 7) (ask 123 (leaf 7) (ask 60 (leaf 7) part4_387))))

def part4_4087 : Tree :=
  (ask 70 (ask 11 (ask 18 (ask 32 (leaf 7) (leaf 3)) (leaf 3)) (leaf 3)) (ask 175 (ask 11 (ask 18 (leaf 7) (leaf 3)) (leaf 3)) (ask 49 (ask 60 (leaf 7) part4_387) (leaf 7))))

def part4_4088 : Tree :=
  (ask 119 (leaf 5) (ask 149 (leaf 5) (ask 49 (ask 29 (leaf 5) (leaf 3)) (ask 42 (leaf 2) (leaf 7)))))

def part4_4089 : Tree :=
  (ask 56 (leaf 2) (leaf 7))

def part4_4090 : Tree :=
  (ask 84 (ask 119 (leaf 5) (leaf 7)) (ask 98 (ask 168 (leaf 5) (leaf 7)) (leaf 7)))

def part4_4091 : Tree :=
  (ask 49 (ask 84 (ask 9 (leaf 5) (ask 39 (leaf 5) part4_479)) (ask 112 (leaf 3) (ask 79 part4_387 (leaf 7)))) (ask 42 (ask 56 (leaf 2) (ask 70 (leaf 2) (leaf 7))) (ask 16 (ask 91 part4_211 part4_4089) (ask 35 part4_3880 part4_4090))))

def part4_4092 : Tree :=
  (ask 56 (ask 18 (leaf 7) (ask 53 (leaf 7) (ask 88 (leaf 7) (leaf 5)))) (leaf 7))

def part4_4093 : Tree :=
  (ask 116 (leaf 7) (ask 37 (ask 112 (ask 17 (leaf 5) (leaf 3)) (leaf 7)) (ask 35 (ask 70 (leaf 5) (leaf 7)) (ask 49 part4_3609 part4_4074))))

def part4_4094 : Tree :=
  (ask 91 (ask 126 (ask 6 (leaf 5) (ask 36 (leaf 5) (leaf 3))) (ask 112 (leaf 3) (ask 196 part4_211 (leaf 7)))) (ask 70 (ask 175 (ask 15 (leaf 5) (leaf 3)) (ask 42 (leaf 2) (leaf 7))) (ask 49 (ask 84 (leaf 5) (leaf 7)) (ask 56 part4_3651 part4_4074))))

def part4_4095 : Tree :=
  (ask 98 (ask 203 (leaf 5) (leaf 7)) (leaf 7))

def part4_4096 : Tree :=
  (ask 175 (ask 15 (leaf 5) (leaf 3)) (leaf 7))

def part4_4097 : Tree :=
  (ask 119 (ask 189 (leaf 5) (leaf 7)) (leaf 7))

def part4_4098 : Tree :=
  (ask 105 (leaf 5) (ask 140 (leaf 5) (leaf 7)))

def part4_4099 : Tree :=
  (ask 105 (ask 140 (leaf 5) (leaf 7)) (leaf 7))

def part4_4100 : Tree :=
  (ask 5 (ask 70 (ask 105 (leaf 5) (leaf 7)) (leaf 7)) (ask 19 (ask 84 (ask 119 (leaf 5) (leaf 7)) (leaf 7)) (ask 56 (ask 91 part4_3651 (leaf 7)) (ask 98 part4_3732 (leaf 7)))))

def part4_4101 : Tree :=
  (ask 23 (ask 168 (ask 98 (leaf 5) (ask 203 (leaf 5) (leaf 7))) (ask 44 (ask 119 part4_387 (leaf 7)) (ask 35 part4_3880 part4_4095))) (ask 49 (ask 84 (ask 119 (leaf 5) part4_3623) (ask 70 part4_4096 part4_4097)) (ask 35 (ask 70 part4_4098 part4_4099) (ask 12 (leaf 7) part4_4100))))

def part4_4102 : Tree :=
  (ask 56 (leaf 5) (ask 91 (leaf 5) (ask 196 (leaf 5) (leaf 7))))

def part4_4103 : Tree :=
  (ask 56 (ask 81 (leaf 5) (ask 11 (ask 6 (leaf 5) (leaf 3)) (leaf 7))) (ask 25 (ask 70 (ask 15 (leaf 5) (leaf 3)) (leaf 7)) (ask 91 (ask 196 (leaf 5) (leaf 7)) (ask 98 part4_3703 (leaf 7)))))

def part4_4104 : Tree :=
  (ask 91 (ask 56 (ask 6 (leaf 5) (ask 36 (leaf 5) (leaf 3))) (ask 49 (leaf 3) (ask 196 part4_314 (leaf 7)))) (ask 70 (ask 175 (ask 5 (leaf 5) (leaf 3)) (ask 42 (leaf 2) (leaf 7))) (ask 56 (ask 126 (leaf 5) (leaf 7)) (ask 98 part4_3703 (leaf 7)))))

def part4_4105 : Tree :=
  (ask 49 (leaf 3) (leaf 7))

def part4_4106 : Tree :=
  (ask 18 (leaf 5) (leaf 7))

def part4_4107 : Tree :=
  (ask 203 (ask 18 (leaf 5) (leaf 7)) (leaf 7))

def part4_4108 : Tree :=
  (ask 12 (ask 42 (ask 77 (leaf 5) (leaf 7)) (leaf 7)) (ask 19 (ask 49 (ask 84 (leaf 5) (leaf 7)) (leaf 7)) (ask 56 (ask 91 part4_3651 (leaf 7)) (ask 168 part4_4107 (leaf 7)))))

def part4_4109 : Tree :=
  (ask 25 (ask 35 (ask 70 (leaf 5) (ask 105 (leaf 5) (leaf 7))) (ask 88 (ask 98 (leaf 5) part4_4105) (ask 70 part4_3538 (leaf 7)))) (ask 98 (ask 168 (ask 203 (leaf 5) part4_4106) (ask 203 part4_4106 (leaf 7))) (ask 35 (ask 70 part4_3538 (leaf 7)) (ask 5 (leaf 7) part4_4108))))

def part4_4110 : Tree :=
  (ask 58 (ask 98 (leaf 5) (ask 203 (leaf 5) (ask 23 (leaf 5) (leaf 7)))) (ask 163 (ask 98 (leaf 5) (ask 203 (leaf 5) (leaf 7))) (ask 23 (ask 98 part4_59 (leaf 7)) (ask 30 part4_3953 (leaf 7)))))

def part4_4111 : Tree :=
  (ask 203 (ask 3 (leaf 5) (leaf 3)) (leaf 7))

def part4_4112 : Tree :=
  (ask 65 (ask 15 (leaf 5) (leaf 3)) (leaf 7))

def part4_4113 : Tree :=
  (ask 203 (ask 33 (leaf 5) (leaf 7)) (leaf 7))

def part4_4114 : Tree :=
  (ask 5 (ask 70 (ask 105 (leaf 5) (leaf 7)) (leaf 7)) (ask 19 (ask 49 (ask 84 (leaf 5) (leaf 7)) (leaf 7)) (ask 56 (ask 91 part4_3651 (leaf 7)) (ask 98 part4_4113 (leaf 7)))))

def part4_4115 : Tree :=
  (ask 23 (ask 65 (ask 56 (leaf 3) (ask 35 part4_508 part4_3687)) (ask 93 (ask 98 (leaf 5) part4_3647) (ask 98 part4_4111 (leaf 7)))) (ask 35 (ask 105 (ask 70 (leaf 5) part4_3812) (ask 140 part4_4112 (leaf 7))) (ask 42 (ask 77 part4_3652 (leaf 7)) (ask 12 (leaf 7) part4_4114))))

def part4_4116 : Tree :=
  (ask 175 (ask 5 (leaf 5) (leaf 3)) (leaf 7))

def part4_4117 : Tree :=
  (ask 56 (leaf 5) (leaf 7))

def part4_4118 : Tree :=
  (ask 42 (ask 77 (leaf 5) (leaf 7)) (ask 70 (ask 105 (leaf 5) (leaf 7)) (ask 98 (ask 168 (leaf 5) (leaf 7)) (leaf 7))))

def part4_4119 : Tree :=
  (ask 24 (leaf 7) (ask 29 (leaf 7) (ask 34 (leaf 7) (ask 11 part4_4117 part4_4118))))

def part4_4120 : Tree :=
  (ask 35 (ask 70 (ask 105 (leaf 5) (ask 140 (leaf 5) part4_2045)) (ask 105 (ask 140 (leaf 5) part4_2045) (ask 140 part4_2045 (leaf 7)))) (ask 130 (ask 140 (ask 70 (leaf 5) part4_3538) (ask 70 part4_4116 (leaf 7))) (ask 9 (ask 49 part4_3609 (leaf 7)) (ask 19 (leaf 7) part4_4119))))

def part4_4121 : Tree :=
  (ask 189 (ask 19 (leaf 5) (leaf 3)) (leaf 7))

def part4_4122 : Tree :=
  (ask 42 (ask 77 (leaf 5) (leaf 7)) (ask 49 (ask 84 (leaf 5) (leaf 7)) (ask 56 (ask 91 (leaf 5) (leaf 7)) (leaf 7))))

def part4_4123 : Tree :=
  (ask 8 (leaf 7) (ask 13 (leaf 7) (ask 33 (leaf 7) (ask 35 part4_3880 part4_4122))))

def part4_4124 : Tree :=
  (ask 56 (leaf 5) (ask 126 (leaf 5) (leaf 7)))

def part4_4125 : Tree :=
  (ask 56 (ask 161 (ask 1 (leaf 5) (leaf 3)) (leaf 7)) (leaf 7))

def part4_4126 : Tree :=
  (ask 42 (ask 77 (leaf 5) (leaf 7)) (ask 56 (ask 91 (leaf 5) (leaf 7)) (ask 98 (ask 168 (leaf 5) (leaf 7)) (leaf 7))))

def part4_4127 : Tree :=
  (ask 24 (leaf 7) (ask 29 (leaf 7) (ask 34 (leaf 7) (ask 35 part4_3880 part4_4126))))

def part4_4128 : Tree :=
  (ask 98 (ask 18 (leaf 5) (ask 88 (leaf 5) (leaf 7))) (ask 168 (ask 203 (leaf 5) (leaf 7)) (leaf 7)))

def part4_4129 : Tree :=
  (ask 35 (ask 60 (ask 70 (leaf 5) (leaf 7)) (leaf 7)) (ask 42 (ask 77 (ask 32 (leaf 5) (leaf 7)) (leaf 7)) (ask 98 (ask 168 part4_3647 (leaf 7)) (leaf 7))))

def part4_4130 : Tree :=
  (ask 30 (ask 60 (ask 70 (leaf 5) (ask 105 (leaf 5) (leaf 7))) (ask 95 (ask 70 (leaf 5) (leaf 7)) (leaf 7))) (ask 37 (ask 32 (ask 42 (leaf 5) (leaf 7)) (leaf 7)) (ask 65 (ask 100 part4_3166 (leaf 7)) (leaf 7))))

def part4_4131 : Tree :=
  (ask 1 (ask 56 (ask 91 (ask 126 part4_176 (leaf 7)) (leaf 7)) (leaf 7)) (ask 13 (ask 98 (ask 168 part4_830 (leaf 7)) (leaf 7)) (ask 70 (ask 105 part4_3812 (leaf 7)) (ask 77 part4_3695 (leaf 7)))))

def part4_4132 : Tree :=
  (ask 42 (ask 77 (ask 32 (ask 37 (leaf 5) part4_1446) (ask 67 part4_2370 (leaf 7))) (ask 112 (ask 147 part4_3136 (leaf 7)) (leaf 7))) (ask 49 (ask 84 (ask 119 part4_2836 (leaf 7)) (leaf 7)) (ask 19 (leaf 7) (ask 24 (leaf 7) part4_4131))))

def part4_4133 : Tree :=
  (ask 9 (ask 114 (ask 49 (ask 84 (leaf 5) part4_3563) (ask 84 part4_4121 (leaf 7))) (ask 23 (ask 98 part4_3703 (leaf 7)) (ask 3 (leaf 7) part4_4123))) (ask 11 (ask 116 (ask 91 part4_4124 part4_4125) (ask 19 (leaf 7) part4_4127)) (ask 23 (ask 58 part4_4128 part4_4129) (ask 35 part4_4130 part4_4132))))

def part4_4134 : Tree :=
  (ask 4 (ask 154 (ask 67 (ask 74 part4_4086 part4_4087) (ask 189 part4_4088 part4_4091)) (ask 207 (ask 11 part4_4092 part4_4093) (ask 16 part4_4094 part4_4101))) (ask 16 (ask 161 (ask 126 part4_4102 part4_4103) (ask 46 part4_4104 part4_4109)) (ask 53 (ask 168 part4_4110 part4_4115) (ask 25 part4_4120 part4_4133))))

def part4_4135 : Tree :=
  (ask 140 (ask 30 (leaf 5) (ask 60 (leaf 5) (ask 2 (leaf 3) (leaf 2)))) (ask 40 (ask 26 (leaf 7) (ask 10 (leaf 5) (leaf 2))) (leaf 2)))

def part4_4136 : Tree :=
  (ask 10 (leaf 5) (ask 20 (leaf 5) (ask 30 (leaf 5) (leaf 2))))

def part4_4137 : Tree :=
  (ask 10 (ask 17 (ask 3 (leaf 7) (ask 15 (leaf 5) (leaf 3))) (leaf 5)) (ask 40 (ask 19 (leaf 7) (ask 25 (leaf 5) (leaf 3))) (leaf 3)))

def part4_4138 : Tree :=
  (ask 10 (leaf 5) (ask 25 (leaf 5) (ask 40 (leaf 5) (leaf 3))))

def part4_4139 : Tree :=
  (ask 124 (leaf 7) (ask 194 (ask 19 (leaf 7) (leaf 3)) (ask 10 (leaf 5) (leaf 2))))

def part4_4140 : Tree :=
  (ask 1 (ask 22 (leaf 7) (leaf 5)) (ask 15 (leaf 5) (ask 50 (leaf 5) (leaf 7))))

def part4_4141 : Tree :=
  (ask 175 (ask 20 (ask 10 (leaf 5) (ask 40 (leaf 5) part4_1551)) (ask 10 (ask 30 (leaf 5) (leaf 2)) (leaf 2))) (ask 56 (leaf 3) (ask 26 (ask 19 (leaf 7) (leaf 3)) (ask 10 (leaf 5) (leaf 2)))))

def part4_4142 : Tree :=
  (ask 8 (leaf 3) (ask 38 (leaf 3) (ask 10 (leaf 5) (ask 2 (leaf 3) (leaf 2)))))

def part4_4143 : Tree :=
  (ask 26 (ask 68 (ask 40 (leaf 7) (ask 2 (leaf 3) (leaf 2))) (leaf 2)) (leaf 2))

def part4_4144 : Tree :=
  (ask 19 (ask 26 (ask 40 (leaf 7) (ask 82 (leaf 7) part4_1551)) (ask 12 (ask 40 (leaf 7) (leaf 2)) (leaf 2))) (ask 56 (leaf 3) (ask 182 (ask 22 (leaf 5) (leaf 3)) (ask 175 part4_643 (leaf 7)))))

def part4_4145 : Tree :=
  (ask 82 (leaf 7) (ask 208 (leaf 7) (ask 140 (ask 10 (leaf 5) (leaf 3)) (ask 12 (leaf 7) (leaf 2)))))

def part4_4146 : Tree :=
  (ask 4 (leaf 5) (ask 2 (leaf 3) (leaf 2)))

def part4_4147 : Tree :=
  (ask 140 (ask 26 (ask 40 (ask 12 (leaf 7) part4_508) (leaf 3)) (ask 10 (leaf 5) (ask 40 (leaf 5) part4_1551))) (ask 91 (ask 12 (ask 26 (leaf 7) (leaf 2)) (leaf 2)) (ask 166 (leaf 7) (ask 119 part4_4146 part4_2045))))

def part4_4148 : Tree :=
  (ask 140 (leaf 5) (ask 1 (ask 22 (leaf 7) (ask 10 (leaf 5) (leaf 2))) (ask 15 (leaf 5) (ask 50 (leaf 5) (leaf 7)))))

def part4_4149 : Tree :=
  (ask 140 (ask 8 (ask 22 (leaf 7) (ask 10 (leaf 5) (leaf 3))) (ask 15 (leaf 5) (ask 50 (leaf 5) (leaf 7)))) (ask 63 (ask 168 (ask 13 (leaf 5) (leaf 3)) (leaf 7)) (ask 56 (ask 91 (leaf 5) (leaf 7)) (ask 1 (leaf 7) part4_2147))))

def part4_4150 : Tree :=
  (ask 70 (ask 175 (ask 47 (ask 89 part4_4135 part4_4136) (ask 10 (leaf 5) part4_1997)) (ask 140 (ask 26 part4_4137 part4_4138) (ask 47 part4_4139 part4_4140))) (ask 77 (ask 140 (ask 145 part4_4141 part4_4142) (ask 49 part4_4143 part4_4144)) (ask 89 (ask 96 part4_4145 part4_4147) (ask 175 part4_4148 part4_4149))))

def part4_4151 : Tree :=
  (ask 12 (ask 19 (ask 33 (leaf 7) (leaf 3)) (leaf 3)) (leaf 3))

def part4_4152 : Tree :=
  (ask 119 (ask 12 (ask 19 (leaf 7) (leaf 3)) (leaf 3)) (ask 12 (leaf 7) (ask 140 (ask 15 (leaf 5) (leaf 3)) (ask 63 (leaf 5) part4_3553))))

def part4_4153 : Tree :=
  (ask 77 (ask 140 (leaf 3) (ask 12 (leaf 7) (ask 2 (leaf 3) (leaf 2)))) (ask 12 (leaf 7) (ask 140 (ask 15 (leaf 5) (leaf 3)) (ask 91 (leaf 5) (leaf 7)))))

def part4_4154 : Tree :=
  (ask 33 (leaf 7) (ask 138 (leaf 7) (ask 77 (ask 27 (leaf 5) (leaf 3)) (ask 70 (leaf 5) part4_3553))))

def part4_4155 : Tree :=
  (ask 140 (ask 70 (ask 15 (leaf 5) (ask 30 (leaf 5) (leaf 3))) (ask 77 (leaf 3) (ask 161 part4_211 part4_2045))) (ask 126 (ask 91 (leaf 5) (ask 161 (leaf 5) (leaf 7))) (ask 119 (ask 84 (leaf 5) part4_3614) (ask 70 part4_2045 part4_3603))))

def part4_4156 : Tree :=
  (ask 33 (leaf 7) (ask 15 (leaf 5) (leaf 3)))

def part4_4157 : Tree :=
  (ask 54 (leaf 7) (leaf 3))

def part4_4158 : Tree :=
  (ask 12 (ask 33 (leaf 7) (ask 138 (leaf 7) (ask 54 (leaf 7) part4_508))) (ask 70 (ask 47 (ask 33 (leaf 7) part4_508) (leaf 5)) (ask 75 (ask 117 (leaf 7) part4_4156) (ask 33 part4_4157 (leaf 3)))))

def part4_4159 : Tree :=
  (ask 77 (ask 12 (ask 19 (ask 33 (leaf 7) (leaf 3)) (leaf 3)) (leaf 3)) (ask 182 (ask 12 (ask 19 (leaf 7) (leaf 3)) (leaf 3)) (ask 12 (leaf 7) (ask 70 (leaf 5) part4_3683))))

def part4_4160 : Tree :=
  (ask 175 (leaf 5) (ask 2 (ask 51 (leaf 7) (ask 15 (leaf 5) (leaf 3))) (ask 30 (leaf 5) (ask 65 (leaf 5) (leaf 7)))))

def part4_4161 : Tree :=
  (ask 12 (leaf 5) (ask 2 (leaf 3) (leaf 2)))

def part4_4162 : Tree :=
  (ask 10 (ask 45 (leaf 5) (leaf 7)) (leaf 7))

def part4_4163 : Tree :=
  (ask 17 (ask 98 (ask 3 (ask 10 (leaf 7) (leaf 3)) (leaf 3)) (ask 66 (leaf 7) (ask 77 part4_4161 part4_2045))) (ask 175 (ask 10 (leaf 5) (ask 45 (leaf 5) (leaf 7))) (ask 38 (ask 98 part4_59 (leaf 7)) (ask 49 part4_3609 part4_4162))))

def part4_4164 : Tree :=
  (ask 42 (ask 19 (leaf 7) (ask 54 (leaf 7) (ask 89 (leaf 7) (leaf 5)))) (leaf 7))

def part4_4165 : Tree :=
  (ask 91 (ask 126 (leaf 5) (leaf 7)) (leaf 7))

def part4_4166 : Tree :=
  (ask 82 (leaf 7) (ask 119 (ask 49 (ask 4 (leaf 5) (leaf 2)) (ask 77 (leaf 3) (leaf 7))) (ask 63 (ask 98 (leaf 5) (leaf 7)) (ask 70 part4_2045 part4_4165))))

def part4_4167 : Tree :=
  (ask 63 (ask 98 (leaf 5) (leaf 7)) (ask 70 (ask 175 (leaf 5) (leaf 7)) (leaf 7)))

def part4_4168 : Tree :=
  (ask 182 (ask 147 (ask 12 (leaf 5) (ask 42 (leaf 5) part4_1551)) (ask 161 (leaf 3) (ask 42 (leaf 5) part4_3683))) (ask 91 (ask 49 (leaf 2) (ask 63 (leaf 2) (leaf 7))) (ask 119 (ask 189 part4_305 part4_3683) (ask 42 part4_3652 part4_4167))))

def part4_4169 : Tree :=
  (ask 154 (ask 9 (leaf 5) (leaf 3)) (ask 63 (leaf 2) (leaf 7)))

def part4_4170 : Tree :=
  (ask 49 (leaf 5) (ask 98 (leaf 3) (leaf 7)))

def part4_4171 : Tree :=
  (ask 175 (ask 1 (leaf 7) (ask 15 (leaf 5) (leaf 7))) (leaf 7))

def part4_4172 : Tree :=
  (ask 84 (leaf 5) (ask 119 (leaf 5) (leaf 7)))

def part4_4173 : Tree :=
  (ask 8 (ask 63 (ask 98 (leaf 5) (leaf 7)) (leaf 7)) (ask 15 (ask 70 (ask 175 (leaf 5) (leaf 7)) (leaf 7)) (ask 42 (ask 112 part4_3866 (leaf 7)) (ask 49 part4_3693 (leaf 7)))))

def part4_4174 : Tree :=
  (ask 13 (ask 6 (ask 63 (ask 27 (leaf 7) part4_370) (leaf 7)) (ask 168 (ask 63 (leaf 5) part4_3687) (ask 49 part4_4169 part4_4167))) (ask 20 (ask 70 (ask 175 (leaf 5) part4_2080) (ask 119 part4_4170 part4_4171)) (ask 34 (ask 49 part4_4172 part4_3693) (ask 1 (leaf 7) part4_4173))))

def part4_4175 : Tree :=
  (ask 56 (ask 98 (ask 77 (ask 119 (leaf 3) part4_4151) (ask 182 part4_4151 part4_4152)) (ask 203 (ask 182 part4_4151 part4_4153) (ask 12 part4_4154 part4_4155))) (ask 140 (ask 26 (ask 40 part4_4158 part4_4159) (ask 70 part4_4160 part4_4163)) (ask 96 (ask 12 part4_4164 part4_4166) (ask 77 part4_4168 part4_4174))))

def part4_4176 : Tree :=
  (ask 75 (leaf 7) (ask 180 (leaf 7) (ask 56 (ask 6 (leaf 5) (leaf 3)) (ask 42 (leaf 5) part4_3892))))

def part4_4177 : Tree :=
  (ask 110 (leaf 7) (ask 180 (leaf 7) (ask 49 (ask 4 (leaf 5) (leaf 2)) (ask 42 (leaf 5) (leaf 7)))))

def part4_4178 : Tree :=
  (ask 68 (leaf 7) (ask 173 (leaf 7) (ask 49 (ask 29 (leaf 5) (leaf 3)) (ask 42 (leaf 5) (leaf 7)))))

def part4_4179 : Tree :=
  (ask 77 (ask 112 (leaf 5) (leaf 7)) (ask 84 (ask 119 (leaf 5) (leaf 7)) (leaf 7)))

def part4_4180 : Tree :=
  (ask 42 (ask 77 (leaf 5) (ask 84 (ask 29 (leaf 5) (leaf 3)) (ask 112 (leaf 5) (leaf 7)))) (ask 49 (ask 84 (leaf 5) (ask 119 (leaf 5) (leaf 7))) (ask 63 (ask 98 (leaf 5) (leaf 7)) (ask 70 part4_3538 part4_4179))))

def part4_4181 : Tree :=
  (ask 68 (leaf 7) (ask 103 (leaf 7) (ask 42 (leaf 5) (ask 56 (leaf 5) (leaf 7)))))

def part4_4182 : Tree :=
  (ask 42 (ask 33 (leaf 7) (ask 103 (leaf 7) (ask 17 (leaf 5) (leaf 2)))) (leaf 7))

def part4_4183 : Tree :=
  (ask 112 (ask 42 (leaf 5) (ask 77 (leaf 5) (leaf 7))) (ask 42 (ask 147 (ask 22 (leaf 5) (leaf 3)) (leaf 7)) (ask 98 (ask 203 part4_59 (leaf 7)) (ask 49 part4_3609 part4_4056))))

def part4_4184 : Tree :=
  (ask 77 (leaf 5) (ask 182 (leaf 5) (ask 147 (ask 2 (leaf 5) (leaf 3)) (leaf 7))))

def part4_4185 : Tree :=
  (ask 77 (ask 182 (leaf 5) (leaf 7)) (leaf 7))

def part4_4186 : Tree :=
  (ask 147 (ask 77 (leaf 5) (ask 182 (leaf 5) (leaf 7))) (ask 56 (ask 161 (ask 1 (leaf 5) (leaf 3)) (leaf 7)) (ask 63 (ask 98 (leaf 5) (leaf 7)) (ask 70 part4_3538 part4_4185))))

def part4_4187 : Tree :=
  (ask 22 (leaf 7) (leaf 3))

def part4_4188 : Tree :=
  (ask 77 (ask 22 (leaf 5) (leaf 3)) (ask 63 (leaf 5) (leaf 7)))

def part4_4189 : Tree :=
  (ask 147 (ask 37 (leaf 5) (leaf 3)) (leaf 7))

def part4_4190 : Tree :=
  (ask 140 (ask 10 (leaf 5) (leaf 3)) (leaf 7))

def part4_4191 : Tree :=
  (ask 77 (ask 147 (leaf 5) (leaf 7)) (leaf 7))

def part4_4192 : Tree :=
  (ask 16 (ask 79 (leaf 7) (ask 184 (leaf 7) (ask 56 part4_472 part4_2558))) (ask 8 (ask 119 (ask 1 part4_4187 (leaf 3)) (ask 64 (leaf 7) part4_4188)) (ask 42 (ask 22 (leaf 5) part4_4189) (ask 50 part4_4190 part4_4191))))

def part4_4193 : Tree :=
  (ask 94 (leaf 7) (ask 25 (leaf 5) (leaf 3)))

def part4_4194 : Tree :=
  (ask 63 (leaf 3) (leaf 7))

def part4_4195 : Tree :=
  (ask 63 (ask 13 (leaf 5) (leaf 3)) (leaf 7))

def part4_4196 : Tree :=
  (ask 56 (ask 91 (leaf 5) (leaf 7)) (ask 70 (ask 105 (leaf 5) (leaf 7)) (leaf 7)))

def part4_4197 : Tree :=
  (ask 56 (ask 1 (leaf 5) (leaf 3)) (leaf 7))

def part4_4198 : Tree :=
  (ask 63 (ask 98 (leaf 5) (leaf 7)) (leaf 7))

def part4_4199 : Tree :=
  (ask 56 (leaf 5) (ask 161 (leaf 5) (leaf 7)))

end TetraStereo.Combinatorics.Universal.Recover.Adaptive
