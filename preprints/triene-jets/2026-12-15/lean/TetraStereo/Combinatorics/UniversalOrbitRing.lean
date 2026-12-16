import TetraStereo.Combinatorics.UniversalOrbitRead

/-! # Translated triene readings on a periodic chain

Coordinates are specified on a grid of 0.0001 Å. The eighteen positions
entering the three E tests are exactly the corresponding original triene
positions up to translation. Other positions were adjusted to accommodate
a single inter-ring bond. Each consecutive pair loses H30 of its first
ring and H41 of its second ring. Site equivalence holds for an arbitrary
normal at each block, with either strict or weak margin comparisons.
-/
namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.Chain
open HexagonStrip Twist
noncomputable section

abbrev Grid := Fin 3 → ℤ

def grid : ℕ → Grid
  | 0 => ![-27252,-13635,33142]
  | 1 => ![-13892,-13301,33476]
  | 2 => ![-5492,-21930,42525]
  | 3 => ![1113,-32777,34311]
  | 4 => ![8729,-29365,21751]
  | 5 => ![18231,-40945,18305]
  | 6 => ![29701,-36660,9144]
  | 7 => ![24093,-35652,-5006]
  | 8 => ![33142,-27252,-13635]
  | 9 => ![33476,-13892,-13301]
  | 10 => ![42525,-5492,-21930]
  | 11 => ![36833,3710,-32483]
  | 12 => ![24838,12696,-28671]
  | 13 => ![20512,20629,-40745]
  | 14 => ![8464,29680,-40184]
  | 15 => ![-5006,24093,-35652]
  | 16 => ![-13635,33142,-27252]
  | 17 => ![-13301,33476,-13892]
  | 18 => ![-21930,42525,-5492]
  | 19 => ![-34068,35274,330]
  | 20 => ![-30081,23760,9571]
  | 21 => ![-41606,19114,18480]
  | 22 => ![-37102,9295,29301]
  | 23 => ![-35652,-5006,24093]
  | 24 => ![-32452,-20511,39758]
  | 25 => ![-8692,-6425,26860]
  | 26 => ![39758,-32452,-20511]
  | 27 => ![26860,-8692,-6425]
  | 28 => ![-20511,39758,-32452]
  | 29 => ![-6425,26860,-8692]
  | 30 => ![1640,-16102,48275]
  | 31 => ![7441,-38026,41573]
  | 32 => ![1733,-28461,13351]
  | 33 => ![23420,-45260,26878]
  | 34 => ![33714,-27100,12554]
  | 35 => ![23558,-45610,-9438]
  | 36 => ![48146,922,-15080]
  | 37 => ![44712,9851,-36921]
  | 38 => ![17820,5556,-24587]
  | 39 => ![28994,27318,-42749]
  | 40 => ![10958,37862,-33292]
  | 41 => ![-10633,20094,-44052]
  | 42 => ![-15930,46449,2719]
  | 43 => ![-40027,42424,6002]
  | 44 => ![-26813,15374,3423]
  | 45 => ![-46024,27873,23234]
  | 46 => ![-27516,12639,33274]
  | 47 => ![-45578,-9445,23303]
  | 48 => ![-12619,-27449,48812]
  | 49 => ![-6331,-40238,31204]
  | 50 => ![13983,-19889,22215]
  | 51 => ![12490,-49155,13937]
  | 52 => ![37890,-43901,8878]
  | 53 => ![14217,-31198,-5884]
  | 54 => ![49904,-11985,-26712]
  | 55 => ![33183,-3116,-40215]
  | 56 => ![28670,19392,-20948]
  | 57 => ![20324,13677,-49139]
  | 58 => ![6932,34520,-49866]
  | 59 => ![-2071,16074,-28733]
  | 60 => ![-25429,50778,-11694]
  | 61 => ![-40028,31276,-7875]
  | 62 => ![-21832,27083,15871]
  | 63 => ![-49096,14244,12234]
  | 64 => ![-44466,9273,37344]
  | 65 => ![-31018,-4825,14232]
  | _ => 0

def step : Grid := ![8152,-38950,89037]

def angstrom (g : Grid) : Q := fun i => (g i : ℚ) / 10000

def coord (k i : ℕ) : Q := angstrom (grid i) + (k : ℚ) • angstrom step

def reads (k : ℕ) (s : Bool) (i : Fin 3) (m : V) (z : Fin 6 → ℝ) :=
  let a := site i
  let p := positions (coord k)
  Pose.Relax.Accepts (p a.b - p a.a) (a.normals .E p) m
    (z (i.castAdd 3)) (z (i.natAdd 3)) s

theorem retained : ∀ i : Fin 3, let a := site i
    angstrom (grid a.a) = coordinates a.a ∧
    angstrom (grid a.b) = coordinates a.b ∧
    ∀ j : Fin 4, let t := a.arms .E j
      angstrom (grid t.1) = coordinates t.1 ∧ angstrom (grid t.2) = coordinates t.2 := by
  decide +kernel

private theorem displacement (k a b : ℕ)
    (ha : angstrom (grid a) = coordinates a) (hb : angstrom (grid b) = coordinates b) :
    positions (coord k) b - positions (coord k) a =
      positions coordinates b - positions coordinates a := by
  simp only [positions,← lift_sub,coord,ha,hb,add_sub_add_right_eq_sub]

theorem reads_iff (k : ℕ) (s : Bool) (i : Fin 3) (m : V) (z : Fin 6 → ℝ) :
    reads k s i m z ↔ Triple.check s i m z := by
  obtain ⟨ha,hb,h⟩ := retained i
  have axis := displacement k _ _ ha hb
  have arms (j : Fin 4) := displacement k _ _ (h j).1 (h j).2
  have rays : (site i).normals .E (positions (coord k)) =
      (site i).normals .E (positions coordinates) := by
    funext j
    rw [Site.normals,Site.normals,axis,arms j]
  simp only [reads,Triple.check,axis,rays]

assert_kernel_only retained
assert_kernel_only reads_iff
end
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.Chain
