import TetraStereo.Combinatorics.LeapGateLayout

namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.LeapGate
open HexagonStrip FM
open scoped InnerProductSpace
noncomputable section

/-! Extension by a pair of square readings, retaining the uniform
correction estimate for the whole earlier circuit. -/

variable {n k : ℕ}

def headIx (k : ℕ) (i : Fin 2) : Fin (k+2) := ⟨i.val,by omega⟩

def pair {α : Type} (w : Fin 2 → α) (v : Fin k → α) : Fin (k+2) → α :=
  Fin.cons (w 0) (Fin.cons (w 1) v)

@[simp] theorem pair_head {α : Type} (w : Fin 2 → α) (v : Fin k → α) (i : Fin 2) :
    pair w v (headIx k i) = w i := by fin_cases i <;> rfl

@[simp] theorem pair_old {α : Type} (w : Fin 2 → α) (v : Fin k → α) (i : Fin k) :
    pair w v i.succ.succ = v i := by simp [pair]

@[simp] theorem drop_pair {α : Type} (w : Fin 2 → α) (v : Fin k → α) :
    drop (pair w v) = v := by funext i; simp [drop]

theorem pair_all {P : Fin (k+2) → Prop} (h : ∀ i, P (headIx k i))
    (g : ∀ i : Fin k, P i.succ.succ) : ∀ i, P i := by
  intro i
  refine Fin.cases (h 0) ?_ i
  intro j
  exact Fin.cases (motive := fun l => P l.succ) (h 1) g j

namespace Layout

variable (D : Layout n k) (w : Fin 2 → Wire k)

def extend : Layout n (k+2) where
  input i z := D.input i (drop z)
  drive := pair (fun i z => w i (drop z)) (fun i z => D.drive i (drop z))
  encode x := pair (fun i => chart (w i (obs (D.encode x)))) (D.encode x)

@[simp] theorem encode_head (x : Vec n) (i : Fin 2) :
    (D.extend w).encode x (headIx k i) = chart (w i (obs (D.encode x))) :=
  by simp only [extend,pair_head]

@[simp] theorem encode_old (x : Vec n) (i : Fin k) :
    (D.extend w).encode x i.succ.succ = D.encode x i := by simp only [extend,pair_old]

@[simp] theorem encode_tail (x : Vec n) : drop ((D.extend w).encode x) = D.encode x :=
  by simp only [extend,drop_pair]

@[simp] theorem drive_head (z : Table (k+2)) (i : Fin 2) :
    (D.extend w).drive (headIx k i) z = w i (drop z) := by
  simp only [extend,pair_head]

@[simp] theorem drive_old (z : Table (k+2)) (i : Fin k) :
    (D.extend w).drive i.succ.succ z = D.drive i (drop z) := by
  simp only [extend,pair_old]

@[simp] theorem read_tail (p : Field (k+2)) : (D.extend w).read p = D.read (drop p) := by
  funext i
  simp only [read,extend,obs_drop]

variable {D w}

theorem Test.tail {x : Vec n} {p : Field (k+2)} {d : ℝ}
    (ht : (D.extend w).Test x p d) : D.Test x (drop p) d := by
  refine ⟨fun i => ?_,by rw [← read_tail D w]; exact ht.2⟩
  have h := ht.1 i.succ.succ
  simp only [drive_old,obs_apply] at h
  rw [obs_drop]
  simp only [drop,obs_apply]
  simpa only [drop,obs_apply] using h

structure Drives (w : Fin 2 → Wire k) : Prop where
  aff : ∀ j, Aff k (w j)
  center : ∀ j, w j (obs (refField k)) = 0
  small : ∀ p, Valid p → ∀ j, |w j (obs p)| ≤ 1/8

theorem Good.extend (h : D.Good) (hw : Drives w) : (D.extend w).Good where
  input i := (h.input i).drop
  drive := by
    apply pair_all
    · intro i
      simp only [Layout.extend,pair_head]
      exact (hw.aff i).drop
    · intro i
      simp only [Layout.extend,pair_old]
      exact (h.drive i).drop
  continuous := by
    apply continuous_pi
    apply pair_all
    · intro i
      simp only [encode_head]
      exact chart_continuous.comp ((hw.aff i).continuous.comp h.continuous)
    · intro i
      simp only [encode_old]
      exact (continuous_apply i).comp h.continuous
  center := by
    apply funext
    apply pair_all
    · intro i
      rw [encode_head,h.center,hw.center]
      rfl
    · intro i
      rw [encode_old,h.center]
      rfl
  charted := by
    intro x hx
    apply pair_all
    · intro i
      exact ⟨_,hw.small _ (h.valid hx) i,encode_head D w x i⟩
    · intro i
      rw [encode_old]
      exact h.charted x hx i
  exactRows := by
    intro x hx
    apply pair_all
    · intro i
      simp only [obs_apply,drive_head,← obs_drop,encode_tail,encode_head,
        chart_H,chart_X,sub_self,abs_zero,le_refl,and_self]
    · intro i
      simp only [obs_apply,drive_old,← obs_drop,encode_tail,encode_old]
      simpa only [obs_apply] using h.exactRows x hx i
  extract := by
    intro x hx
    rw [read_tail,encode_tail,h.extract x hx]
  correction := by
    obtain ⟨K,hk,hc⟩ := h.correction
    obtain ⟨L,hl,hlip⟩ := lips hw.aff
    refine ⟨K + 2000*(1+L*K),by positivity,fun x hx p hp d hd ht => ?_⟩
    have hv : Valid (drop p) := fun i => hp i.succ.succ
    have hu := hc x hx (drop p) hv d hd ht.tail
    apply pair_all
    · intro i
      have hh := ht.1 (headIx k i)
      simp only [obs_apply,drive_head,← obs_drop] at hh
      have hv' := (hlip i).2 _ _ hv (h.valid hx) (K*d) (mul_nonneg hk hd) hu
      have h₁ : d ≤ (1+L*K)*d := by nlinarith [mul_nonneg (mul_nonneg hl hk) hd]
      have h₂ : |X (measured (p (headIx k i))) - w i (obs (D.encode x))| ≤ (1+L*K)*d := by
        have hg := abs_le.mp hh.2
        have ht' := abs_le.mp hv'
        exact abs_le.mpr (by constructor <;> linarith)
      rw [encode_head]
      exact (gate_correct (hp _) (hw.small _ (h.valid hx) i)
        (hd.trans h₁) (hh.1.trans h₁) h₂).1.trans (by linarith [mul_nonneg hk hd])
    · intro i
      rw [encode_old]
      exact (hu i).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hd)

end Layout
assert_kernel_only Layout.Good.extend

end
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.LeapGate
