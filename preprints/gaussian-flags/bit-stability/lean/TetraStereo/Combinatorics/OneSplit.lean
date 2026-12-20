import TetraStereo.Combinatorics.PositiveSchedules

/-! # A single selector comparison by equality in contraction

The midpoint comparison is exact when translating both endpoints by
the third point preserves their distance. Two signed charts that share
a direction and its opposite have precisely this property. No common
chart is required for the two endpoints.
-/
namespace Graviterra.GridMetric
open SignedOrbit SignedSelection RankForcing RankForcing.Table Replication BorrowedBit
noncomputable section

/-- Equality in the contraction proof forces equality in each comparison
used there, in particular the one at the original endpoint. -/
theorem shared_midpoint {F : Type*} (D : CubeChart.Cone F) (A B H : F)
    (isometry : D.q (D.sum A H) (D.sum B H) = D.q A B) :
    4 * D.q A (D.mid B H) = 2 * D.q A B + 2 * D.q A H - D.q B H := by
  have z := D.cat A H (D.mid B H)
  rw [D.symm _ (D.mid A H), D.symm _ A, D.symm _ H] at z
  rw [CubeChart.Cone.sum, CubeChart.Cone.sum, D.scaled 2 (by norm_num)] at isometry
  exact le_antisymm (D.cat B H A) (by linarith only [z, isometry, D.second B H])

private theorem split_arithmetic {t a b c d : ℝ} (ht : 1 ≤ t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (tri : Real.sqrt a ≤ Real.sqrt b + Real.sqrt c)
    (bb : 4*b ≤ 2+2/t^2) (cc : 4*c ≤ 2/t^2)
    (eq : 2*a = d+1) : d ≤ 6/t := by
  rw [show 2/t^2 = 2*(1/t^2) by ring] at bb cc
  rw [show 6/t = 6*(1/t) by ring]
  have tp : 0 < t := by linarith
  have u : 1/t^2 ≤ 1/t := one_div_le_one_div_of_le tp (by nlinarith)
  have v : 1/t ≤ 1 := (div_le_iff₀ tp).mpr (by linarith)
  have rb : Real.sqrt b ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have rc : Real.sqrt c ≤ 1/t := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_pow,one_pow]
    linarith [show 0 ≤ 1/t^2 by positivity]
  have bound := mul_le_mul rb rc (Real.sqrt_nonneg _) zero_le_one
  have e := pow_le_pow_left₀ (Real.sqrt_nonneg _) tri 2
  rw [Real.sq_sqrt ha, add_sq, Real.sq_sqrt hb, Real.sq_sqrt hc] at e
  linarith only [bb,cc,e,bound,u,eq]

variable {S : Rules} (h : Output S) {ι : Type} [Fintype ι] [DecidableEq ι]
  (u : ι ↪ ℕ)
local notation "G" => realized S

/-- The two signed charts agree at both ends of the shared line. -/
theorem schedule_shared_midpoint (p : Equiv.Perm (Bits ι)) (x y : ι → ℝ)
    (pos : schedule h u p y = schedule h u 1 y)
    (neg : schedule h u p (-y) = schedule h u 1 (-y))
    (energy : ∑ i, (x i - y i)^2 = 2) :
    2 * sq (G) (schedule h u p x) (schedule h u 1 ((2:ℝ)⁻¹ • (x+y))) =
      sq (G) (schedule h u 1 x) (schedule h u p x) + 1 := by
  let E := (family h u).chartAt p
  let D := (family h u).chartAt 1
  simp only [chart_eq] at pos neg ⊢
  change E.read y = D.read y at pos
  change E.read (-y) = D.read (-y) at neg
  change 2 * (cone (G)).q (E.read x) (D.read ((2:ℝ)⁻¹ • (x+y))) =
      (cone (G)).q (D.read x) (E.read x) + 1
  have tr := E.translate D x x y pos neg
  rw [E.add, D.add, pos] at tr
  have m := shared_midpoint (cone (G)) _ _ _ tr
  have ey : (cone (G)).q (E.read x) (D.read y) = 2 := by
    rw [← pos, E.euclid, energy]
  rw [D.midpoint, (cone (G)).symm (D.read x)]
  rw [ey, D.euclid, energy] at m
  linarith only [m]

/-- One split suffices. The comparison points need not share a chart. -/
theorem one_split (p : Equiv.Perm (Bits ι)) (x y : ι → ℝ) (W V : Flag (termRank S))
    {t : ℝ} (ht : 1 ≤ t)
    (pos : schedule h u p y = schedule h u 1 y)
    (neg : schedule h u p (-y) = schedule h u 1 (-y))
    (energy : ∑ i, (x i - y i)^2 = 2)
    (aw : sq (G) (schedule h u p x) W = 1)
    (av : sq (G) (schedule h u p x) V = 1)
    (nw : sq (G) (schedule h u 1 ((2:ℝ)⁻¹ • (x+y))) W = 1/2)
    (nv : sq (G) (schedule h u 1 ((2:ℝ)⁻¹ • (x+y))) V = 1/2)
    (sep : 2-2/t^2 ≤ sq (G) W V) :
    sq (G) (schedule h u 1 x) (schedule h u p x) ≤ 6/t := by
  let A := schedule h u p x
  let N := schedule h u 1 ((2:ℝ)⁻¹ • (x+y))
  have tri := triangle (G) A N (half (G) W V)
  rw [sq_symm (G) (half (G) W V) N] at tri
  have e := schedule_shared_midpoint h u p x y pos neg energy
  refine split_arithmetic ht (cost_nonneg _ _ _) (cost_nonneg _ _ _) (cost_nonneg _ _ _)
    tri ?_ ?_ ?_
  · have z := cat (G) W V A
    change sq (G) A W = 1 at aw
    change sq (G) A V = 1 at av
    rw [aw, av] at z
    linarith only [z, sep]
  · have z := cat (G) W V N
    change sq (G) N W = 1/2 at nw
    change sq (G) N V = 1/2 at nv
    rw [nw, nv] at z
    linarith only [z, sep]
  · exact e

/-- Two candidates for the midpoint of W,V. The slack in their four
squared distances bounds their squared separation. -/
theorem split_diameter {F : Type*} (D : CubeChart.Cone F) (W V N P : F) :
    D.q N P + D.q W V ≤ D.q N W + D.q N V + D.q P W + D.q P V := by
  have a := D.cat W V N
  have b := D.cat W V P
  have c := D.cat N P (D.mid W V)
  rw [D.symm _ N, D.symm _ P] at c
  linarith only [a,b,c,D.pos (D.mid W V) (D.mid N P)]

theorem schedule_shared_scale (p : Equiv.Perm (Bits ι)) (x y : ι → ℝ)
    (pos : schedule h u p y = schedule h u 1 y)
    (neg : schedule h u p (-y) = schedule h u 1 (-y)) :
    sq (G) (schedule h u 1 x) (schedule h u p x) =
      4 * sq (G) (schedule h u 1 ((2:ℝ)⁻¹ • (x+y)))
        (schedule h u p ((2:ℝ)⁻¹ • (x+y))) := by
  let E := (family h u).chartAt p
  let D := (family h u).chartAt 1
  simp only [chart_eq] at pos neg ⊢
  change E.read y = D.read y at pos
  change E.read (-y) = D.read (-y) at neg
  change (cone (G)).q (D.read x) (E.read x) =
      4 * (cone (G)).q (D.read ((2:ℝ)⁻¹ • (x+y))) (E.read ((2:ℝ)⁻¹ • (x+y)))
  have hn : (0:ℝ) ≤ 2⁻¹ := by norm_num
  rw [D.smul _ hn, E.smul _ hn, (cone (G)).scaled _ hn, D.translate E x x y pos.symm neg.symm]
  ring

/-- A single selector estimate of order 1/t² gives the same order for
the squared jump, without a doubling argument. -/
theorem one_split_sharp (p : Equiv.Perm (Bits ι)) (x y : ι → ℝ) (W V : Flag (termRank S))
    {t : ℝ} (_ht : 1 ≤ t)
    (pos : schedule h u p y = schedule h u 1 y)
    (neg : schedule h u p (-y) = schedule h u 1 (-y))
    (nw : sq (G) (schedule h u 1 ((2:ℝ)⁻¹ • (x+y))) W = 1/2)
    (nv : sq (G) (schedule h u 1 ((2:ℝ)⁻¹ • (x+y))) V = 1/2)
    (nw' : sq (G) (schedule h u p ((2:ℝ)⁻¹ • (x+y))) W = 1/2)
    (nv' : sq (G) (schedule h u p ((2:ℝ)⁻¹ • (x+y))) V = 1/2)
    (sep : 2-2/t^2 ≤ sq (G) W V) :
    sq (G) (schedule h u 1 x) (schedule h u p x) ≤ 8/t^2 := by
  rw [schedule_shared_scale h u p x y pos neg, show 8/t^2 = 4*(2/t^2) by ring]
  let N := schedule h u 1 ((2:ℝ)⁻¹ • (x+y))
  let P := schedule h u p ((2:ℝ)⁻¹ • (x+y))
  have z := split_diameter (cone (G)) W V N P
  change sq (G) N P + sq (G) W V ≤ sq (G) N W + sq (G) N V + sq (G) P W + sq (G) P V at z
  dsimp only [N,P] at z
  rw [nw,nv,nw',nv'] at z
  linarith only [z,sep]

#print axioms shared_midpoint
#print axioms schedule_shared_midpoint
#print axioms one_split
#print axioms split_diameter
#print axioms schedule_shared_scale
#print axioms one_split_sharp
end
end Graviterra.GridMetric
