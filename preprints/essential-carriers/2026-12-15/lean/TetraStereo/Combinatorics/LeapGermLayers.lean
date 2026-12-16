import TetraStereo.Combinatorics.LeapGermPlane

/-! # Separating nonincident ring edges and connectors by height -/
namespace TetraStereo.Combinatorics.Universal.LeapGerm.Drawing
noncomputable section
variable {n : ℕ} {v : ℚ}
def floorZ (b : Block n) : ℝ := (level b:ℝ) + 1/2

@[local simp] private theorem v32 {α : Type} (a b c : α) : ![a,b,c] (2 : Fin 3) = c := rfl

@[local simp] private theorem v85 {α : Type} (a b c d e f g h : α) : ![a,b,c,d,e,f,g,h] (5 : Fin 8) = f := rfl
theorem height_grid (n : ℕ) (v : ℚ) (i : ℕ) (j : Fin 8) :
    grid n v i j 2 = if j = 6 then 19*v/2 else 0 := by
  fin_cases j <;> split <;> rename_i he <;> first | (exfalso; exact absurd he (by decide)) | rfl | norm_num [grid,localPose,Z,axis,side]

theorem height_origin (n : ℕ) (v : ℚ) (i : ℕ) :
    (origin n v i 2 : ℝ) = i + 3/2 := by
  induction i with
  | zero => norm_num [origin,anchor,localPose,Z]
  | succ i ih =>
    norm_num [origin,height_grid,Z,ih, show (2 : Fin 8) ≠ 6 by decide,show (5 : Fin 8) ≠ 6 by decide]
    ring

theorem height (v : ℚ) (i : Fin n) (j : Fin 8) :
    pt v (some i,j) 2 = floorZ (some i) + if j = 6 then 19*(v:ℝ)/2 else 0 := by
  simp [pt,pose,height_grid,height_origin,floorZ,level]
  split <;> push_cast <;> ring

theorem exit_height (v : ℚ) (a : Block n) :
    pt v (a,leave a) 2 = floorZ a := by
  cases a with
  | none => norm_num [leave,pt,pose,anchor,localPose,Z,floorZ,level]
  | some i => simp [height,leave]

theorem edge_range (h : Window n v) (a : Block n) (e : Fin 8)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    edgePt v a e t 2 < floorZ a + 1 ∧
      (a ≠ none → floorZ a ≤ edgePt v a e t 2) ∧
      (a = none → edgePt v a e t 2 ≤ floorZ a) := by
  obtain ⟨h₀,h₁⟩ := ht
  simp only [edgePt,interp]
  cases a with
  | none =>
    have anchor_le (j : Fin 8) : pt v ((none : Block n),j) 2 ≤ floorZ (none : Block n) := by
      fin_cases j <;> norm_num [pt,pose,anchor,localPose,Z,level,floorZ]
    have z := add_le_add (mul_le_mul_of_nonneg_left (anchor_le (src e)) (sub_nonneg.mpr h₁))
      (mul_le_mul_of_nonneg_left (anchor_le (dst e)) h₀)
    exact ⟨by linarith,fun ne => (ne rfl).elim,fun _ => by linarith⟩
  | some i =>
    have lo (j : Fin 8) : floorZ (some i) ≤ pt v (some i,j) 2 := by
      rw [height]
      split <;> linarith [h.1]
    have hi (j : Fin 8) : pt v (some i,j) 2 ≤ floorZ (some i) + 1/2 := by
      rw [height]
      split <;> linarith [h.2.1]
    have lower := add_le_add (mul_le_mul_of_nonneg_left (lo (src e)) (sub_nonneg.mpr h₁))
      (mul_le_mul_of_nonneg_left (lo (dst e)) h₀)
    have upper := add_le_add (mul_le_mul_of_nonneg_left (hi (src e)) (sub_nonneg.mpr h₁))
      (mul_le_mul_of_nonneg_left (hi (dst e)) h₀)
    exact ⟨by linarith,fun _ => by linarith,by simp⟩

theorem separate {a b : Block n} (h : level a < level b) :
    floorZ a + 1 ≤ floorZ b ∧ b ≠ none := by
  refine ⟨?_,fun he => by simp [he,level] at h⟩
  have z : (level a : ℝ) + 1 ≤ level b := by exact_mod_cast h
  unfold floorZ
  linarith

theorem level_inj : Function.Injective (level (n := n)) := by
  rintro (_|i) (_|j) <;> simp [level,Fin.ext_iff]

def connector (v : ℚ) (a b : Block n) (u : ℝ) :=
  interp (pt v (a,leave a)) (pt v (b,5)) u

theorem connector_eq (v : ℚ) (a b : Block n) (h : level b = level a + 1) (u : ℝ)
    (i : Fin 3) : connector v a b u i = pt v (a,leave a) i + u * (Z i:ℝ) := by
  simp [connector,interp,pt,bridge_exact v a b h]
  ring

theorem connector_height (v : ℚ) (a b : Block n) (h : level b = level a + 1) (u : ℝ) :
    connector v a b u 2 = floorZ a + u := by
  simp [connector_eq v a b h,exit_height,Z]

theorem at_start (v : ℚ) (a b : Block n) : connector v a b 0 = pt v (a,leave a) := by
  funext i
  simp [connector,interp]

theorem at_end (v : ℚ) (a b : Block n) : connector v a b 1 = pt v (b,5) := by
  funext i
  simp [connector,interp]

theorem connector_inj (v : ℚ) (a b : Block n) (h : level b = level a + 1) :
    pt v (a,leave a) ≠ pt v (b,5) := by
  have hy := connector_height v a b h 1
  rw [at_end] at hy
  intro e
  rw [← e,exit_height] at hy
  linarith

assert_kernel_only edge_range
assert_kernel_only connector_inj
end
end TetraStereo.Combinatorics.Universal.LeapGerm.Drawing
