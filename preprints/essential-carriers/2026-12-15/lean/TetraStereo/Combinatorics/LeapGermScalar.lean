import TetraStereo.Combinatorics.LeapGermArc
import Mathlib.Data.Fintype.Option

/-! # A deletion-minimal infeasible system of n + 2 scalar comparisons

Row none is the upper anchor slab. Row (some none) is the anchor carrier.
Every remaining row tests one tilted carrier. The witnesses additionally
respect the horizontal bound and have height at least eleven.
-/
namespace TetraStereo.Combinatorics.Universal.LeapGerm
noncomputable section

structure Point where
  x : ℝ
  y : ℝ
  z : ℝ

def Sphere (P : Point) := P.x^2 + P.y^2 + P.z^2 = 225
def Safe (P : Point) := Sphere P ∧ P.x^2 + P.y^2 ≤ 104 ∧ 11 ≤ P.z

abbrev Row (n : ℕ) := Option (Option (Fin n))
variable {n : ℕ} {v : ℝ}

def Tilt (v : ℝ) (P : Point) (i : Fin n) :=
  10*radius v < P.z - v * proj (param i) P.x P.y

def row (v : ℝ) (P : Point) : Row n → Prop
  | none => P.z ≤ 11
  | some none => 10 < P.x
  | some (some i) => Tilt v P i

theorem impossible (hn : 3 ≤ n) (h : Window n v)
    {P : Point} (s : Sphere P) (z : P.z ≤ 11) (x : 10 < P.x)
    (t : ∀ i : Fin n, Tilt v P i) : False := by
  obtain ⟨vp,vu,_,kv⟩ := h
  unfold Sphere at s
  have zp : 0 < P.z := by
    let i : Fin n := ⟨0,by omega⟩
    have dot : -160 ≤ proj (param i) P.x P.y := by
      nlinarith [proj_sq (param i) P.x P.y,
        sq_nonneg (-gy (param i)*P.x + gx (param i)*P.y),sq_nonneg P.z]
    have r : 0 ≤ radius v := Real.sqrt_nonneg _
    have r' : 1 ≤ radius v := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg v])
    have e := t i
    unfold Tilt at e
    nlinarith [mul_le_mul_of_nonneg_left dot vp.le]
  have width : 104 ≤ P.x^2+P.y^2 := by nlinarith
  obtain ⟨i,hi⟩ := cover hn x width
  have e := t i
  unfold Tilt at e
  linarith only [z,kv,e,mul_le_mul_of_nonneg_left hi vp.le]

theorem omit_tilt (hn : 3 ≤ n) (h : Window n v) (i : Fin n) :
    ∃ P : Point, Safe P ∧ P.z = 11 ∧ 10 < P.x ∧ ∀ j : Fin n, j ≠ i → Tilt v P j := by
  obtain ⟨p,l,u,k⟩ := inward hn i
  refine ⟨⟨gx p,gy p,11⟩,⟨?_,(circle p).le,le_rfl⟩,rfl,gx_strict l u,fun j ne => ?_⟩
  · simp only [Sphere,circle]
    norm_num
  have e := far (p := p) ⟨l.le,u.le⟩ (param_mem hn j) (spacing hn).1 (k j ne)
  simp only [Tilt]
  linarith only [h.2.2.1,mul_lt_mul_of_pos_left e h.1]

theorem omit_x (hn : 3 ≤ n) (h : Window n v) :
    ∃ P : Point, Safe P ∧ P.z = 11 ∧ ∀ j : Fin n, Tilt v P j := by
  refine ⟨⟨-10,2,11⟩,by norm_num [Safe,Sphere],rfl,fun j => ?_⟩
  have p := param_mem hn j
  have a := gx_min p
  have b : gy (param j) ≤ 2 := by nlinarith [circle (param j)]
  have t : proj (param j) (-10) 2 ≤ -96 := by unfold proj; linarith
  have hd := spacing hn
  have d : 0 < 1-delta n^2 := by nlinarith [hd.1,hd.2.1]
  have y : 0 < 104*v*(1-delta n^2) := mul_pos (by linarith [h.1]) d
  simp only [Tilt]
  linarith only [h.1,h.2.2.1,y,mul_le_mul_of_nonneg_left t h.1.le]

theorem omit_z (hn : 3 ≤ n) (h : Window n v) :
    ∃ P : Point, Safe P ∧ 10 < P.x ∧ ∀ j : Fin n, Tilt v P j := by
  refine ⟨⟨975/97,0,1080/97⟩,by norm_num [Safe,Sphere],by norm_num,fun j => ?_⟩
  have dot := proj_bound (param j)
    (show (975/97:ℝ)^2 + 0^2 ≤ 104 by norm_num)
  have hd := spacing hn
  have b := mul_le_mul_of_nonneg_left (show delta n^2 ≤ 1/100 by nlinarith [hd.1,hd.2.1]) h.1.le
  simp only [Tilt]
  linarith only [h.2.1,h.2.2.1,b,mul_le_mul_of_nonneg_left dot h.1.le]

theorem minimal (hn : 3 ≤ n) (h : Window n v) :
    Fintype.card (Row n) = n+2 ∧
    (¬ ∃ P : Point, Sphere P ∧ ∀ i : Row n, row v P i) ∧
    ∀ i : Row n, ∃ P : Point, Safe P ∧ ∀ j : Row n, j ≠ i → row v P j := by
  refine ⟨by simp [Row],?_,?_⟩
  · rintro ⟨P,s,t⟩
    exact impossible hn h s (t none) (t (some none)) (fun i => t (some (some i)))
  rintro (_|(_|i))
  · obtain ⟨P,s,x,t⟩ := omit_z hn h
    refine ⟨P,s,?_⟩
    rintro (_|(_|j)) ne
    · exact (ne rfl).elim
    · exact x
    · exact t j
  · obtain ⟨P,s,z,t⟩ := omit_x hn h
    refine ⟨P,s,?_⟩
    rintro (_|(_|j)) ne
    · exact z.le
    · exact (ne rfl).elim
    · exact t j
  obtain ⟨P,s,z,x,t⟩ := omit_tilt hn h i
  refine ⟨P,s,?_⟩
  rintro (_|(_|j)) ne
  · exact z.le
  · exact x
  exact t j (fun e => ne (e ▸ rfl))

assert_kernel_only impossible
assert_kernel_only omit_tilt
assert_kernel_only omit_x
assert_kernel_only omit_z
assert_kernel_only minimal
end
end TetraStereo.Combinatorics.Universal.LeapGerm
