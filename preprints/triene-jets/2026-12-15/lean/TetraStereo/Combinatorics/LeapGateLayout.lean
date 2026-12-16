import TetraStereo.Combinatorics.LeapGateWire

namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.LeapGate
open HexagonStrip FM
open scoped InnerProductSpace
noncomputable section

/-! A structural system reads an input vector and prescribes one X
and one H per ring. A free input has the tautological X row. -/

structure Layout (n k : ℕ) where
  input : Fin n → Wire k
  drive : Fin k → Wire k
  encode : Vec n → Field k

variable {n k : ℕ}

namespace Layout

def read (D : Layout n k) (p : Field k) : Vec n := fun i => D.input i (obs p)

def Rows (D : Layout n k) (p : Field k) (d : ℝ) : Prop :=
  ∀ i, |H (obs p i)-9/25| ≤ d ∧ |X (obs p i)-D.drive i (obs p)| ≤ d

def Test (D : Layout n k) (x : Vec n) (p : Field k) (d : ℝ) : Prop :=
  D.Rows p d ∧ ∀ i, |D.read p i - x i| ≤ d

structure Good (D : Layout n k) : Prop where
  input : ∀ i, Aff k (D.input i)
  drive : ∀ i, Aff k (D.drive i)
  continuous : Continuous D.encode
  center : D.encode 0 = refField k
  charted : ∀ x, Box x → ∀ i, ∃ t : ℝ, |t| ≤ 1/8 ∧ D.encode x i = chart t
  exactRows : ∀ x, Box x → D.Rows (D.encode x) 0
  extract : ∀ x, Box x → D.read (D.encode x) = x
  correction : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, Box x → ∀ p, Valid p →
    ∀ d : ℝ, 0 ≤ d → D.Test x p d → ∀ i, ‖p i - D.encode x i‖ ≤ K*d

variable {D : Layout n k}

theorem Good.valid (h : D.Good) {x : Vec n} (hx : Box x) : Valid (D.encode x) := by
  intro i
  obtain ⟨t,ht,e⟩ := h.charted x hx i
  rw [e]
  exact chart_signed ht

theorem Good.margin (h : D.Good) {x : Vec n} (hx : Box x)
    (k' : Fin k) (i : Fin 3) (j : Fin 4) :
    (63/100 : ℝ) <
      ⟪D.encode x k',(Chain.probe k' i).normals .E Chain.point j⟫_ℝ /
        ‖(Chain.probe k' i).normals .E Chain.point j‖ := by
  obtain ⟨t,ht,e⟩ := h.charted x hx k'
  rw [e]
  exact actual_margin k' ht i j

theorem Good.read_continuous (h : D.Good) : Continuous D.read :=
  continuous_pi fun i => (h.input i).continuous

theorem Good.unique (h : D.Good) {x : Vec n} (hx : Box x) (p : Field k) :
    Valid p ∧ D.Rows p 0 ∧ D.read p = x ↔ p = D.encode x := by
  constructor
  · rintro ⟨hp,hr,he⟩
    obtain ⟨K,_,hc⟩ := h.correction
    have g := hc x hx p hp 0 le_rfl ⟨hr,fun i => by simp [he]⟩
    funext i
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using g i))
  rintro rfl
  exact ⟨h.valid hx,h.exactRows x hx,h.extract x hx⟩

def start (n : ℕ) : Layout n n where
  input i z := ((8 : ℚ) : ℝ) * X (z i)
  drive i z := X (z i)
  encode x i := chart (x i / 8)

private theorem small {x : Vec n} (hx : Box x) (i : Fin n) :
    |x i / 8| ≤ 1/8 := by
  rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ)<8)]
  exact div_le_div_of_nonneg_right (hx i) (by norm_num)

theorem start_good (n : ℕ) : (start n).Good where
  input i := (Aff.x i).scale 8
  drive i := .x i
  continuous := by unfold start; apply continuous_pi; intro i; exact chart_continuous.comp (show Continuous (fun x : Vec n => x i / 8) by fun_prop)
  center := by funext i; simp [start,refField]
  charted x hx i := ⟨_,small hx i,rfl⟩
  exactRows := by
    intro x _ i
    simp only [start,obs_apply,chart_H,sub_self,abs_zero,le_refl,and_self]
  extract := by
    intro x _
    funext i
    simp only [start,read,obs_apply,chart_X]
    norm_num
    ring
  correction := by
    refine ⟨2000,by norm_num,fun x hx p hp d hd h i => ?_⟩
    have hh := (h.1 i).1
    have he := h.2 i
    simp only [start,read,obs_apply] at he hh
    norm_num only [Rat.cast_ofNat] at he
    have ha : |X (measured (p i))-x i/8| ≤ d := by
      have b := abs_le.mp he
      exact abs_le.mpr (by constructor <;> linarith)
    exact (gate_correct (hp i) (small hx i) hd hh ha).1

end Layout
assert_kernel_only Layout.Good.unique
assert_kernel_only Layout.Good.margin
assert_kernel_only Layout.start_good

end
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.LeapGate
