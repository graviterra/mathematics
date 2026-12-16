import TetraStereo.Combinatorics.LeapPoseArc
import TetraStereo.Combinatorics.LeapPoseSeparation

/-! # Infeasibility and a common carrier estimate in scaled coordinates -/
namespace TetraStereo.Combinatorics.Universal.LeapPose
noncomputable section

structure Point where
  x : ℝ
  y : ℝ
  z : ℝ

abbrev Row (n : ℕ) := Option (Option (Fin n))

def Sphere (R : ℝ) (p : Point) := p.x^2 + p.y^2 + p.z^2 = R+1

def Carrier (R t x : ℝ) := 0 < x ∧ t*(R+1) ≤ x^2

def Cut (n : ℕ) (M R t b z : ℝ) :=
  (b-v n M*z)^2 ≤ S M + v n M^2 ∧ 0 < v n M*b + S M*z ∧
    t*(R+1)*(S M*(v n M^2 + S M)) ≤ (v n M*b + S M*z)^2

variable {n : ℕ} {M R t : ℝ}

def Pass (M R t : ℝ) (P : Point) : Row n → Prop
  | none => P.y^2 ≤ 1 ∧ Carrier R t P.x
  | some none => P.z^2 ≤ 1 ∧ Carrier R t P.x
  | some (some i) => Cut n M R t (proj M (param M i) P.x P.y) P.z

theorem impossible (h : Good n M R t) (P : Point) (sp : Sphere R P) :
    ¬ ∀ r : Row n, Pass M R t P r := by
  intro yes
  obtain ⟨hy,hx,_⟩ := yes none
  obtain ⟨hz,_⟩ := yes (some none)
  unfold Sphere at sp
  obtain ⟨i,hi⟩ := cover h.count h.size hx hy (by linarith [h.low])
  obtain ⟨lo,_,sq,b⟩ := tilt h.count h.size
  have s := sizeS h.size
  have a : v n M*P.z ≤ v n M := mul_le_of_le_one_right (by linarith) (by nlinarith)
  have c := (yes (some (some i))).1
  rw [← sq] at c
  exact (sq_lt_sq' (by linarith) (by linarith) : (S M*w n M-v n M)^2 <
    (proj M (param M i) P.x P.y-v n M*P.z)^2).not_ge c

theorem cut_of_bounds (h : Good n M R t) {b z : ℝ}
    (l : -3 < b-v n M*z) (u : b-v n M*z ≤ S M*w n M-v n M)
    (c : (S M-3)*v n M ≤ v n M*b + S M*z) :
    Cut n M R t b z := by
  have s := sizeS h.size
  obtain ⟨lo,_,sq,a⟩ := tilt h.count h.size
  have p : 0 < (S M-3)*v n M := mul_pos (by linarith) (by linarith)
  refine ⟨?_,p.trans_le c,(cap h).2.le.trans (pow_le_pow_left₀ p.le c 2)⟩
  rw [← sq]
  exact sq_le_sq' (by linarith) u

theorem cut_one (h : Good n M R t) {b : ℝ} (lo : S M-5 < b) (hi : b < S M*w n M) :
    Cut n M R t b 1 := by
  have s := sizeS h.size
  obtain ⟨l,u,_⟩ := tilt h.count h.size
  exact cut_of_bounds h (by linarith) (by linarith)
    (by linarith only [u,mul_lt_mul_of_pos_left lo (by linarith : 0 < v n M)])

assert_kernel_only impossible
assert_kernel_only cut_one
end
end TetraStereo.Combinatorics.Universal.LeapPose
