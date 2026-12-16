import TetraStereo.Combinatorics.ShortPhase
import TetraStereo.Combinatorics.ShortMinors
import TetraStereo.Combinatorics.ShortExtend

/-!
# The bounded row construction

Index the matrix by its number of nonconstant rows. A terminal matrix
rules out full support only. Each smaller support needs a certificate
of its own. `test` is deliberately independent of the target field.
-/

namespace Zakharov.Short
open Matrix ShortMinors

def cost (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | t+1 => (t+2)*cost n t*box n (cost n t)

def cap (n t : ℕ) := box n (cost n t)

theorem next (n t : ℕ) : cost n (t+1) = (t+2) * cost n t * cap n t := by
  rw [cost,cap]

theorem cost_pos {n : ℕ} (hn : 0 < n) (t : ℕ) : 0 < cost n t := by
  induction t with
  | zero => exact Nat.one_pos
  | succ t ih => rw [cost]; unfold box; positivity

theorem cost_mono {n : ℕ} (hn : 0 < n) : Monotone (cost n) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [cost]
  have hb : 0 < box n (cost n t) := by unfold box; positivity
  exact (Nat.le_mul_of_pos_left _ (by omega : 0 < t + 2)).trans (Nat.le_mul_of_pos_right _ hb)

def bounds (n t : ℕ) : Fin (t+1) → ℕ := Fin.cons 1 (fun j : Fin t => cap n j.val)

theorem product (n t : ℕ) : (Fintype.card (Fin (t+1))).factorial *
    (∏ i, bounds n t i) = cost n t :=
  initial_product (cap n) (cost n) rfl (next n) t

variable {ι : Type} {n d t p : ℕ}

structure Rows (n : ℕ) (A : Matrix (Fin (t+1)) ι ℤ) : Prop where
  independent : LinearIndependent ℚ (A.map (Int.castRingHom ℚ)).row
  one : ∀ j, A 0 j = 1
  small : ∀ i : Fin t, ∀ j, (A i.succ j).natAbs ≤ cap n i.val

theorem Rows.bound {A : Matrix (Fin (t+1)) ι ℤ} (h : Rows n A) :
    ∀ i j, (A i j).natAbs ≤ bounds n t i := by
  intro i j
  cases i using Fin.cases with
  | zero => simp [bounds,h.one]
  | succ i => simpa [bounds] using h.small i j

theorem Rows.minors {A : Matrix (Fin (t+1)) ι ℤ} (h : Rows n A) (c : Fin (t+1) → ι) :
    (A.submatrix id c).det.natAbs ≤ cost n t :=
  (minor_bound A _ h.bound c).trans (product n t).le

def affine {K : Type} [Field K] (X : ι → Fin d → K) (r : ι → ℤ) : Prop :=
  ∃ c : K, ∃ u : Fin d → K, ∀ i, (r i : K) = c + ∑ j, u j * X i j

theorem affine_one {K : Type} [Field K] (X : ι → Fin d → K) :
    affine X (fun _ => 1) := ⟨1,0,by simp⟩

variable [Fintype ι]

def terminal (A : Matrix (Fin (t+1)) ι ℤ) : Prop :=
  ¬ ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
    ∀ r : ι → ℤ, (fun i => (r i : ℚ)) ∈ Submodule.span ℚ
      (Set.range (A.map (Int.castRingHom ℚ)).row) →
        ∃ v : ℤ, ∑ i, w i * (r i : ℝ) = (v : ℝ)

def test (n d : ℕ) (P : (ι → ℤ) → Prop) : Prop :=
  ∃ t ≤ d, ∃ A : Matrix (Fin (t+1)) ι ℤ, Rows n A ∧ (∀ i, P (A.row i)) ∧ terminal A

/-- A nonterminal matrix admits a further bounded independent row. -/
def improves (n : ℕ) (P : (ι → ℤ) → Prop) : Prop :=
  ∀ {t : ℕ} (A : Matrix (Fin (t+1)) ι ℤ), Rows n A → ¬ terminal A →
    ∃ r : ι → ℤ, (∀ j, (r j).natAbs ≤ cap n t) ∧ P r ∧
      (fun j => (r j : ℚ)) ∉ Submodule.span ℚ (Set.range (A.map (Int.castRingHom ℚ)).row)

theorem construct [Nonempty ι] {P : (ι → ℤ) → Prop} (one : P (fun _ => 1))
    (step : improves n P)
    (stop : ∀ A : Matrix (Fin (d+2)) ι ℤ, Rows n A → (∀ i, P (A.row i)) → False) :
    test n d P := by
  by_contra no
  have build (t : ℕ) (ht : t ≤ d+1) :
      ∃ A : Matrix (Fin (t+1)) ι ℤ, Rows n A ∧ ∀ i, P (A.row i) := by
    induction t with
    | zero =>
      let A : Matrix (Fin 1) ι ℤ := Matrix.of fun _ _ => 1
      letI : Subsingleton (Fin (0+1)) := ⟨by intro i j; omega⟩
      refine ⟨A, ⟨LinearIndependent.of_subsingleton (0 : Fin 1) ?_, fun _ => rfl, fun i => Fin.elim0 i⟩,fun _ => one⟩
      intro heq
      obtain ⟨j⟩ := ‹Nonempty ι›
      have hj : ((1:ℤ) : ℚ) = 0 := congrFun heq j
      norm_num at hj
    | succ t ih =>
      obtain ⟨A,hA,hP⟩ := ih (by omega)
      have hne : ¬terminal A := fun ht' => no ⟨t,by omega,A,hA,hP,ht'⟩
      obtain ⟨r,hr,hpr,hnr⟩ := step A hA hne
      obtain ⟨D,hd,h1,hb,hf⟩ := ShortExtend.extend A (cap n) P r hA.independent hnr
        hA.one hA.small hP hr hpr
      exact ⟨D,⟨hd,h1,hb⟩,hf⟩
  obtain ⟨A,hA,hf⟩ := build (d+1) le_rfl
  exact stop A hA hf

theorem prime_test_of_step [Nonempty ι] [Fact p.Prime] (X : ι → Fin d → ZMod p)
    (step : improves n (affine X)) (hp : cost n (d+1) < p) :
    test n d (affine X) := by
  refine construct (affine_one X) step ?_
  intro A hA hf
  have hi := independent_mod (p := p) A _ hA.bound hA.independent
    (by rw [product]; exact hp)
  have hc := ShortExtend.row_count A X hi hf
  omega

theorem rational_test_of_step [Nonempty ι] (X : ι → Fin d → ℚ)
    (step : improves n (affine X)) : test n d (affine X) := by
  refine construct (affine_one X) step ?_
  intro A hA hf
  have hc := ShortExtend.row_count A X hA.independent hf
  omega

assert_kernel_only construct
assert_kernel_only prime_test_of_step
assert_kernel_only rational_test_of_step
end Zakharov.Short
