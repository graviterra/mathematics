import TetraStereo.Combinatorics.UniversalConicTriple
import TetraStereo.Combinatorics.UniversalPatchSites
import TetraStereo.Combinatorics.UniversalPatchFrame

/-! # Three E sites on one 24-membered ring

The rational coordinates in Å are stored as integers in units of
0.0001 Å. All atoms share one frame. The three double bonds and their
twelve signed cross products are checked on the same position array.
-/
namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple
open HexagonStrip Twist
noncomputable section

private def angstrom (x y z : ℚ) : Q := ![x/10000,y/10000,z/10000]

def coordinates : ℕ → Q
  | 0 => angstrom (-27252) (-13635) 33142
  | 1 => angstrom (-13892) (-13301) 33476
  | 2 => angstrom (-5492) (-21930) 42525
  | 3 => angstrom 391 (-34006) 35222
  | 4 => angstrom 9775 (-29923) 23861
  | 5 => angstrom 18488 (-41539) 19070
  | 6 => angstrom 29344 (-37040) 9287
  | 7 => angstrom 24093 (-35652) (-5006)
  | 8 => angstrom 33142 (-27252) (-13635)
  | 9 => angstrom 33476 (-13892) (-13301)
  | 10 => angstrom 42525 (-5492) (-21930)
  | 11 => angstrom 35222 391 (-34006)
  | 12 => angstrom 23861 9775 (-29923)
  | 13 => angstrom 19070 18488 (-41539)
  | 14 => angstrom 9287 29344 (-37040)
  | 15 => angstrom (-5006) 24093 (-35652)
  | 16 => angstrom (-13635) 33142 (-27252)
  | 17 => angstrom (-13301) 33476 (-13892)
  | 18 => angstrom (-21930) 42525 (-5492)
  | 19 => angstrom (-34006) 35222 391
  | 20 => angstrom (-29923) 23861 9775
  | 21 => angstrom (-41539) 19070 18488
  | 22 => angstrom (-37040) 9287 29344
  | 23 => angstrom (-35652) (-5006) 24093
  | 24 => angstrom (-32452) (-20511) 39758
  | 25 => angstrom (-8692) (-6425) 26860
  | 26 => angstrom 39758 (-32452) (-20511)
  | 27 => angstrom 26860 (-8692) (-6425)
  | 28 => angstrom (-20511) 39758 (-32452)
  | 29 => angstrom (-6425) 26860 (-8692)
  | 30 => angstrom 2683 (-15917) 46503
  | 31 => angstrom 5971 (-40049) 42374
  | 32 => angstrom 3787 (-26346) 15485
  | 33 => angstrom 23262 (-46134) 27724
  | 34 => angstrom 33214 (-27385) 12549
  | 35 => angstrom 23273 (-45585) (-9418)
  | 36 => angstrom 46503 2683 (-15917)
  | 37 => angstrom 42374 5971 (-40049)
  | 38 => angstrom 15485 3787 (-26346)
  | 39 => angstrom 27724 23262 (-46134)
  | 40 => angstrom 12549 33214 (-27385)
  | 41 => angstrom (-9418) 23273 (-45585)
  | 42 => angstrom (-15917) 46503 2683
  | 43 => angstrom (-40049) 42374 5971
  | 44 => angstrom (-26346) 15485 3787
  | 45 => angstrom (-46134) 27724 23262
  | 46 => angstrom (-27385) 12549 33214
  | 47 => angstrom (-45585) (-9418) 23273
  | 48 => angstrom (-11713) (-25491) 50737
  | 49 => angstrom (-7777) (-39910) 31069
  | 50 => angstrom 16257 (-21899) 27382
  | 51 => angstrom 12128 (-48870) 14109
  | 52 => angstrom 37391 (-44392) 9363
  | 53 => angstrom 14243 (-30995) (-4684)
  | 54 => angstrom 50737 (-11713) (-25491)
  | 55 => angstrom 31069 (-7777) (-39910)
  | 56 => angstrom 27382 16257 (-21899)
  | 57 => angstrom 14109 12128 (-48870)
  | 58 => angstrom 9363 37391 (-44392)
  | 59 => angstrom (-4684) 14243 (-30995)
  | 60 => angstrom (-25491) 50737 (-11713)
  | 61 => angstrom (-39910) 31069 (-7777)
  | 62 => angstrom (-21899) 27382 16257
  | 63 => angstrom (-48870) 14109 12128
  | 64 => angstrom (-44392) 9363 37391
  | 65 => angstrom (-30995) (-4684) 14243
  | _ => 0

def siteA : Site ℕ := ⟨0,1,23,24,2,25⟩
def siteB : Site ℕ := ⟨8,9,7,26,10,27⟩
def siteC : Site ℕ := ⟨16,17,15,28,18,29⟩

def site : Fin 3 → Site ℕ := ![siteA,siteB,siteC]

def raw (i : Fin 3) :=
  (Request.read coordinates ⟨⟨site i,.E⟩,0,0⟩).frame

def scale : Fin 4 → ℚ :=
  ![5904452/100000000,4506328/100000000,5904452/100000000,4506328/100000000]

theorem axes : ∀ i, (raw i).axis = (334/10000 : ℚ) • axis i := by decide +kernel

theorem carriers : ∀ i j, (raw i).rays j = scale j • carrier i := by decide +kernel

def reads (i : Fin 3) (m : V) (z : Fin 6 → ℝ) : Prop :=
  let s := site i
  let p := positions coordinates
  Pose.Relax.Accepts (p s.b - p s.a) (s.normals .E p) m (z (i.castAdd 3)) (z (i.natAdd 3)) false

theorem site_iff (i : Fin 3) (m : V) (z : Fin 6 → ℝ) :
    reads i m z ↔ (device i).read m z := by
  have ax : positions coordinates (site i).b - positions coordinates (site i).a =
      ((334/10000 : ℚ) : ℝ) • lift (axis i) := by
    rw [← lift_smul,← axes]
    exact (lift_sub _ _).symm
  have ray : (site i).normals .E (positions coordinates) =
      fun j => (scale j : ℝ) • lift (carrier i) := by
    funext j
    rw [← lift_smul,← carriers]
    simp only [raw,Request.read,lift_cross,lift_sub,positions,Site.normals]
  have d : ∀ j, 0 < scale j := by decide +kernel
  simp only [reads,ax,ray,device,FM.Sensor.read,Measure.dial_eval]
  exact Frame.rescale (by norm_num) (fun j => by exact_mod_cast d j)

assert_kernel_only axes
assert_kernel_only carriers
assert_kernel_only site_iff
end
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple
