import TetraStereo.Combinatorics.UniversalMolSpatialParityHand
import TetraStereo.Combinatorics.UniversalMolSpatialOrient

/-! # Three rational scans decide whether a fragment is planar

Keep the first atom as origin. Find one nonzero offset and then one
independent offset. If both exist, test every atom against the resulting
plane by its signed volume. Missing pivots cover empty, coincident, and
collinear inputs. Each row costs a fixed number of exact RAM operations
with indexed chart access.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Hinge.Net
open HexagonStrip Five HexagonCage.Runtime Path
open scoped InnerProductSpace

variable {I B J : Type} (N : Net I B J)

def crossQ (u v : Point) : Point :=
  ![u 1*v 2-u 2*v 1,u 2*v 0-u 0*v 2,u 0*v 1-u 1*v 0]

private theorem crossQ_cast (u v : Point) :
    xyz (crossQ u v) = cp (xyz u) (xyz v) := by
  ext i
  fin_cases i <;> simp [cp,crossQ,xyz]

private theorem cross_det (u v w : V) : ⟪cp u v,w⟫_ℝ = det u v w := by
  simp [cp,det,PiLp.inner_apply,Fin.sum_univ_succ]
  ring

private theorem ortho_parallel {n u v : V} (nz : u ≠ 0) (perp : ⟪n,u⟫_ℝ = 0)
    (par : cp u v = 0) : ⟪n,v⟫_ℝ = 0 := by
  have h := congrArg (fun w => ⟪n,w⟫_ℝ) (triple_cp u u v)
  dsimp only at h
  rw [par,inner_sub_right,real_inner_smul_right,real_inner_smul_right,perp,mul_zero] at h
  have base : cp u 0 = 0 := by ext i; fin_cases i <;> simp [cp]
  rw [base,inner_zero_right,zero_sub,eq_comm,neg_eq_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (real_inner_self_pos.mpr nz).ne'

theorem planar_zero {b : B} (h : N.Planar b) (o x y z : I)
    (ho : N.atSite b o) (hx : N.atSite b x) (hy : N.atSite b y) (hz : N.atSite b z) :
    N.chartVol b o x y z = 0 := by
  obtain ⟨n,v,nz,plane⟩ := h
  obtain ⟨R,fix,flip⟩ := Motion.reflect_plane n v nz
  have e := flip (N.point b o) (N.point b x) (N.point b y) (N.point b z)
  rw [fix _ (plane x hx),fix _ (plane y hy),fix _ (plane z hz),fix _ (plane o ho)] at e
  have h : (N.chartVol b o x y z : ℝ) = 0 := by
    rw [chartVol_cast,volumeAt]
    linarith only [e]
  exact_mod_cast h

def flatM (b : B) : Meter Bool :=
  let xs := N.sites b
  let v := N.chart b
  (unitOp xs.head?).next fun
    | none => unitOp true
    | some o => (first xs fun x => unitOp (decide (v x-v o ≠ 0))).next fun
      | none => unitOp true
      | some x => (first xs fun y => unitOp (decide (crossQ (v x-v o) (v y-v o) ≠ 0))).next fun
        | none => unitOp true
        | some y => forAll xs fun z => unitOp (decide (N.chartVol b o x y z = 0))

def flat (b : B) := (N.flatM b).out

theorem flatM_steps (b : B) : (N.flatM b).steps ≤ 6 * (N.sites b).length + 7 := by
  simp only [flatM,Meter.next,first,unitOp,forAll,cells_const,loop]
  split <;> dsimp only <;> try omega
  all_goals split <;> dsimp only <;> try omega
  all_goals split <;> dsimp only <;> omega

theorem flat_iff (b : B) : N.flat b = true ↔ N.Planar b := by
  simp only [flat,flatM,Meter.next,first,unitOp,forAll]
  split
  · rename_i empty
    have h := List.head?_eq_none_iff.mp empty
    obtain ⟨n,hn,_⟩ := Motion.triangle_plane 0 0 0
    exact iff_of_true rfl ⟨n,0,hn,fun i hi => by simp [atSite,h] at hi⟩
  rename_i o ho
  have mem : N.atSite b o := List.mem_of_mem_head? (by simp [ho])
  split
  · rename_i none
    obtain ⟨n,hn,_⟩ := Motion.triangle_plane 0 0 0
    refine iff_of_true rfl ⟨n,N.point b o,hn,fun i hi => ?_⟩
    have zero : N.chart b i-N.chart b o = 0 := by
      by_contra ne
      exact List.find?_eq_none.mp none i hi (decide_eq_true ne)
    rw [point,point,← xyz_sub,(xyz_zero _).mpr zero,inner_zero_right]
  rename_i x hx
  have nx : N.point b x-N.point b o ≠ 0 := by
    rw [point,point,← xyz_sub,Ne,xyz_zero]
    have yes := List.find?_some hx
    exact of_decide_eq_true yes
  let u := N.point b x - N.point b o
  have cp_eq (y : I) : cp u (N.point b y-N.point b o) =
      xyz (crossQ (N.chart b x-N.chart b o) (N.chart b y-N.chart b o)) := by
    rw [crossQ_cast,xyz_sub,xyz_sub]; rfl
  split
  · rename_i none
    obtain ⟨n,hn,perp,_⟩ := Motion.triangle_plane (N.point b o) (N.point b x) 0
    refine iff_of_true rfl ⟨n,N.point b o,hn,fun i hi => ortho_parallel nx perp ?_⟩
    rw [cp_eq,xyz_zero]
    by_contra ne
    exact List.find?_eq_none.mp none i hi (decide_eq_true ne)
  rename_i y hy
  rw [List.all_eq_true]
  constructor
  · intro all
    refine ⟨cp u (N.point b y-N.point b o),N.point b o,?_,fun z hz => ?_⟩
    · rw [cp_eq,Ne,xyz_zero]
      have yes := List.find?_some hy
      exact of_decide_eq_true yes
    rw [cross_det]
    change volumeAt o (N.point b) x y z = 0
    rw [← chartVol_cast,of_decide_eq_true (all z hz),Rat.cast_zero]
  intro plane z hz
  exact decide_eq_true (N.planar_zero plane o x y z mem
    (List.mem_of_find?_eq_some hx) (List.mem_of_find?_eq_some hy) hz)

assert_kernel_only planar_zero
assert_kernel_only flatM_steps
assert_kernel_only flat_iff
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Hinge.Net
