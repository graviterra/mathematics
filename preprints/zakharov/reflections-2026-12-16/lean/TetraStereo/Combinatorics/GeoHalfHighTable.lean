import TetraStereo.Combinatorics.GeoHalfHighCert

/-!
# The 108 normalized frames of widths 5 through 10

Rows are indexed by width, endpoint displacement, and bottom parity.
Each record gives two cuts, and four narrower strips indexed by the
possible band offsets at those cuts. An impossible band pair needs no
strip test. No completeness of a search procedure is assumed.
-/
namespace Zakharov.Slice.High
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private def book : ℕ → ℕ → ℕ → ℕ → Plan
  | 5,0,0,0 => ⟨⟨1,-1⟩,⟨2,-1⟩,![![⟨false,-3⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,0⟩]]⟩
  | 5,0,0,1 => ⟨⟨1,-1⟩,⟨2,-1⟩,![![⟨false,-3⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,0⟩]]⟩
  | 5,0,1,0 => ⟨⟨1,-1⟩,⟨1,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-1⟩]]⟩
  | 5,0,1,1 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-1⟩]]⟩
  | 5,1,0,0 => ⟨⟨1,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,0⟩]]⟩
  | 5,1,0,1 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-1⟩]]⟩
  | 5,1,1,0 => ⟨⟨1,-1⟩,⟨1,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-1⟩]]⟩
  | 5,1,1,1 => ⟨⟨1,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-1⟩]]⟩
  | 5,2,0,0 => ⟨⟨1,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-1⟩]]⟩
  | 5,2,0,1 => ⟨⟨1,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,0⟩]]⟩
  | 5,2,1,0 => ⟨⟨1,-1⟩,⟨2,0⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨true,-1⟩]]⟩
  | 5,2,1,1 => ⟨⟨1,-1⟩,⟨2,0⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨true,0⟩]]⟩
  | 6,0,0,0 => ⟨⟨1,-1⟩,⟨2,-1⟩,![![⟨false,-3⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,0⟩]]⟩
  | 6,0,0,1 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,-4⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,0⟩]]⟩
  | 6,0,1,0 => ⟨⟨1,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,0⟩]]⟩
  | 6,0,1,1 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-1⟩]]⟩
  | 6,1,0,0 => ⟨⟨1,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,0⟩]]⟩
  | 6,1,0,1 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-1⟩]]⟩
  | 6,1,1,0 => ⟨⟨1,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-1⟩]]⟩
  | 6,1,1,1 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-2⟩]]⟩
  | 6,2,0,0 => ⟨⟨1,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-1⟩]]⟩
  | 6,2,0,1 => ⟨⟨1,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,0⟩]]⟩
  | 6,2,1,0 => ⟨⟨1,-1⟩,⟨2,0⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,0⟩]]⟩
  | 6,2,1,1 => ⟨⟨1,-1⟩,⟨3,0⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨true,0⟩]]⟩
  | 6,3,0,0 => ⟨⟨1,-1⟩,⟨2,0⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,-1⟩,⟨true,-1⟩]]⟩
  | 6,3,0,1 => ⟨⟨1,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,0⟩]]⟩
  | 6,3,1,0 => ⟨⟨1,0⟩,⟨2,0⟩,![![⟨false,0⟩,⟨true,-1⟩],![⟨false,0⟩,⟨false,1⟩]]⟩
  | 6,3,1,1 => ⟨⟨1,-1⟩,⟨2,0⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨true,0⟩]]⟩
  | 7,0,0,0 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,-4⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,0⟩]]⟩
  | 7,0,0,1 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,-4⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,0⟩]]⟩
  | 7,0,1,0 => ⟨⟨1,-1⟩,⟨1,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-2⟩]]⟩
  | 7,0,1,1 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-1⟩]]⟩
  | 7,1,0,0 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-1⟩]]⟩
  | 7,1,0,1 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,0⟩]]⟩
  | 7,1,1,0 => ⟨⟨1,-1⟩,⟨1,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-2⟩]]⟩
  | 7,1,1,1 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-1⟩]]⟩
  | 7,2,0,0 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-2⟩]]⟩
  | 7,2,0,1 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-1⟩]]⟩
  | 7,2,1,0 => ⟨⟨1,-1⟩,⟨1,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-2⟩]]⟩
  | 7,2,1,1 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-2⟩]]⟩
  | 7,3,0,0 => ⟨⟨1,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-1⟩]]⟩
  | 7,3,0,1 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-2⟩]]⟩
  | 7,3,1,0 => ⟨⟨1,-1⟩,⟨1,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-2⟩]]⟩
  | 7,3,1,1 => ⟨⟨1,-1⟩,⟨2,0⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨true,0⟩]]⟩
  | 8,0,0,0 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,-4⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,0⟩]]⟩
  | 8,0,0,1 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,-5⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,0⟩]]⟩
  | 8,0,1,0 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-1⟩]]⟩
  | 8,0,1,1 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-1⟩]]⟩
  | 8,1,0,0 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-1⟩]]⟩
  | 8,1,0,1 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,0⟩]]⟩
  | 8,1,1,0 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-2⟩]]⟩
  | 8,1,1,1 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-1⟩]]⟩
  | 8,2,0,0 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-2⟩]]⟩
  | 8,2,0,1 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-1⟩]]⟩
  | 8,2,1,0 => ⟨⟨1,-1⟩,⟨3,0⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-1⟩]]⟩
  | 8,2,1,1 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-1⟩]]⟩
  | 8,3,0,0 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-3⟩]]⟩
  | 8,3,0,1 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-1⟩]]⟩
  | 8,3,1,0 => ⟨⟨2,0⟩,⟨2,0⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,0⟩]]⟩
  | 8,3,1,1 => ⟨⟨3,0⟩,⟨3,0⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-1⟩]]⟩
  | 8,4,0,0 => ⟨⟨1,-1⟩,⟨3,0⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-1⟩]]⟩
  | 8,4,0,1 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-2⟩]]⟩
  | 8,4,1,0 => ⟨⟨1,0⟩,⟨2,0⟩,![![⟨false,0⟩,⟨false,-1⟩],![⟨false,0⟩,⟨false,1⟩]]⟩
  | 8,4,1,1 => ⟨⟨2,0⟩,⟨2,0⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨true,-2⟩]]⟩
  | 9,0,0,0 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,-4⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,0⟩]]⟩
  | 9,0,0,1 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,-6⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,0⟩]]⟩
  | 9,0,1,0 => ⟨⟨1,-1⟩,⟨1,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-3⟩]]⟩
  | 9,0,1,1 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-2⟩]]⟩
  | 9,1,0,0 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,0⟩]]⟩
  | 9,1,0,1 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,0⟩]]⟩
  | 9,1,1,0 => ⟨⟨1,-1⟩,⟨1,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-3⟩]]⟩
  | 9,1,1,1 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-2⟩]]⟩
  | 9,2,0,0 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-1⟩]]⟩
  | 9,2,0,1 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-1⟩]]⟩
  | 9,2,1,0 => ⟨⟨1,-1⟩,⟨1,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-3⟩]]⟩
  | 9,2,1,1 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-2⟩]]⟩
  | 9,3,0,0 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-2⟩]]⟩
  | 9,3,0,1 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-1⟩]]⟩
  | 9,3,1,0 => ⟨⟨1,-1⟩,⟨1,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-3⟩]]⟩
  | 9,3,1,1 => ⟨⟨3,0⟩,⟨3,0⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,0⟩]]⟩
  | 9,4,0,0 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-3⟩]]⟩
  | 9,4,0,1 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-2⟩]]⟩
  | 9,4,1,0 => ⟨⟨1,-1⟩,⟨1,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-3⟩]]⟩
  | 9,4,1,1 => ⟨⟨2,0⟩,⟨2,0⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨true,-2⟩]]⟩
  | 10,0,0,0 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,-5⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,0⟩]]⟩
  | 10,0,0,1 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,-6⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,0⟩]]⟩
  | 10,0,1,0 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-1⟩]]⟩
  | 10,0,1,1 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-2⟩]]⟩
  | 10,1,0,0 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,0⟩]]⟩
  | 10,1,0,1 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,0⟩]]⟩
  | 10,1,1,0 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-1⟩]]⟩
  | 10,1,1,1 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-2⟩]]⟩
  | 10,2,0,0 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-1⟩]]⟩
  | 10,2,0,1 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,0⟩]]⟩
  | 10,2,1,0 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-2⟩]]⟩
  | 10,2,1,1 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-2⟩]]⟩
  | 10,3,0,0 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-2⟩]]⟩
  | 10,3,0,1 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-1⟩]]⟩
  | 10,3,1,0 => ⟨⟨2,0⟩,⟨2,0⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,1⟩]]⟩
  | 10,3,1,1 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-2⟩]]⟩
  | 10,4,0,0 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-2⟩]]⟩
  | 10,4,0,1 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-1⟩]]⟩
  | 10,4,1,0 => ⟨⟨2,0⟩,⟨2,0⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,0⟩]]⟩
  | 10,4,1,1 => ⟨⟨2,0⟩,⟨2,0⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨true,-2⟩]]⟩
  | 10,5,0,0 => ⟨⟨3,0⟩,⟨3,0⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-2⟩]]⟩
  | 10,5,0,1 => ⟨⟨2,-1⟩,⟨2,-1⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,-2⟩]]⟩
  | 10,5,1,0 => ⟨⟨2,0⟩,⟨2,0⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨false,0⟩]]⟩
  | 10,5,1,1 => ⟨⟨2,0⟩,⟨2,0⟩,![![⟨false,0⟩,⟨false,0⟩],![⟨false,0⟩,⟨true,-2⟩]]⟩
  | _,_,_,_ => ⟨⟨0,0⟩,⟨0,0⟩,fun _ _ => ⟨false,0⟩⟩

private theorem checked :
    ∀ w d : Fin 6, ∀ x y : Fin 2, 2*d.val ≤ w.val+5 →
    Frame.accepts ⟨x.val,y.val,d.val,w.val+5⟩ (book (w.val+5) d.val x.val y.val) := by
  decide +kernel

theorem certified (X Y d w : ℤ)
    (bottom : 0 ≤ X ∧ X ≤ 1 ∧ 0 ≤ Y ∧ Y ≤ 1)
    (width : 5 ≤ w ∧ w ≤ 10)
    (disp : 0 ≤ 2*d ∧ 2*d ≤ w) :
    ∃ p, Frame.accepts ⟨X,Y,d,w⟩ p := by
  have h := checked ⟨(w-5).toNat,by omega⟩ ⟨d.toNat,by omega⟩
    ⟨X.toNat,by omega⟩ ⟨Y.toNat,by omega⟩ (by dsimp; omega)
  have eq : (⟨X,Y,d,w⟩ : Frame) =
      ⟨X.toNat,Y.toNat,d.toNat,((w-5).toNat:ℤ)+5⟩ := by
    congr 1 <;> omega
  rw [eq]
  exact ⟨_,h⟩

assert_kernel_only certified
end Zakharov.Slice.High
