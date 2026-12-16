import TetraStereo.Combinatorics.LeapJetFrame

namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.LeapGate.Jet
open HexagonStrip FM
open scoped InnerProductSpace
noncomputable section

/-! One rational syntax interpreted both on measured real data and on
formal coordinates. The first channel is X, the second is S. -/

inductive Term (ι : Type)
  | var (i : ι)
  | const (q : ℚ)
  | add (u v : Term ι)
  | scale (q : ℚ) (u : Term ι)

variable {ι κ : Type} {n k : ℕ}
variable {R : Type} [CommRing R] [Algebra ℚ R]
variable {B : Type} [CommRing B] [Algebra ℚ B]

namespace Term

def sub (u v : Term ι) := u.add (v.scale (-1))

def eval (x : ι → R) : Term ι → R
  | var i => x i
  | const q => algebraMap ℚ R q
  | add u v => eval x u + eval x v
  | scale q u => algebraMap ℚ R q * eval x u

@[simp] theorem eval_sub (x : ι → R) (u v : Term ι) :
    eval x (u.sub v) = eval x u - eval x v := by simp [sub,eval,sub_eq_add_neg]

def bind (w : ι → Term κ) : Term ι → Term κ
  | var i => w i
  | const q => const q
  | add u v => add (bind w u) (bind w v)
  | scale q u => scale q (bind w u)

@[simp] theorem eval_bind (w : ι → Term κ) (x : κ → R) (t : Term ι) :
    eval x (bind w t) = eval (fun i => eval x (w i)) t := by
  induction t <;> simp [eval,bind, *]

theorem eval_map (φ : R →ₐ[ℚ] B) (x : ι → R) (t : Term ι) :
    eval (φ ∘ x) t = φ (eval x t) := by
  induction t <;> simp [eval, *,φ.commutes]

def base : Term ι → ℚ
  | var _ => 0
  | const q => q
  | add u v => base u + base v
  | scale q u => q * base u

theorem eval_zero (t : Term ι) : eval (0 : ι → R) t = algebraMap ℚ R t.base := by
  induction t <;> simp [eval,base, *]

theorem eval_nil (x : ι → R) (hx : ∀ i, IsNilpotent (x i)) (t : Term ι) :
    IsNilpotent (eval x t - algebraMap ℚ R t.base) := by
  induction t with
  | var i => simpa only [eval,base,map_zero,sub_zero] using hx i
  | const q => rw [eval,base,sub_self]; exact IsNilpotent.zero
  | add u v hu hv =>
    rw [eval,base,map_add,add_sub_add_comm]
    exact nil_add hu hv
  | scale q u hu =>
    rw [eval,base,map_mul,← mul_sub]
    exact nil_mul hu _

end Term

abbrev Row (k : ℕ) := Term (Fin k × Bool)
abbrev Sites (R : Type) (k : ℕ) := Fin k → Frame R

def values (p : Sites R k) (i : Fin k × Bool) :=
  if i.2 then (p i.1).input else (p i.1).square

def readings (z : Table k) (i : Fin k × Bool) :=
  if i.2 then X (z i.1) else S (z i.1)

def realWire (w : Row k) : Wire k := fun z => Term.eval (readings z) w

def applyRow (p : Sites R k) (w : Row k) : R := Term.eval (values p) w

theorem real_aff (w : Row k) : Aff k (realWire w) := by
  induction w with
  | var i =>
    rcases i with ⟨i,b⟩
    cases b
    · exact .s i
    · exact .x i
  | const q => exact .const q
  | add _ _ u v => exact u.add v
  | scale q _ u => exact u.scale q

theorem real_base (w : Row k) : realWire w (obs (refField k)) = (w.base:ℝ) := by
  have h : readings (obs (refField k)) = 0 := by
    funext ⟨i,b⟩
    cases b <;> simp only [readings,obs_apply,refField,chart_X,chart_S] <;> simp
  rw [realWire,h,Term.eval_zero]
  rfl

def old (w : Row k) : Row (k+2) :=
  Term.bind (fun i => Term.var (i.1.succ.succ,i.2)) w

@[simp] theorem old_real (w : Row k) (z : Table (k+2)) :
    realWire (old w) z = realWire w (drop z) := by
  rw [realWire,old,Term.eval_bind]
  rfl

@[simp] theorem old_row (w : Row k) (p : Sites R (k+2)) :
    applyRow p (old w) = applyRow (drop p) w := by
  rw [applyRow,old,Term.eval_bind]
  rfl

theorem values_nil {p : Sites R k} (hp : ∀ i, (p i).Local) (i : Fin k × Bool) :
    IsNilpotent (values p i) := by
  rcases i with ⟨j,d⟩
  cases d
  · change IsNilpotent ((p j).u^2)
    rw [pow_two]
    exact nil_mul (hp j).near_u _
  change IsNilpotent (p j).input
  rw [(hp j).input_eq]
  exact (hp j).near_u

theorem row_nil {p : Sites R k} (hp : ∀ i, (p i).Local) {w : Row k}
    (hw : realWire w (obs (refField k)) = 0) : IsNilpotent (applyRow p w) := by
  rw [real_base,Rat.cast_eq_zero] at hw
  simpa only [applyRow,hw,map_zero,sub_zero] using Term.eval_nil _ (values_nil hp) w

assert_kernel_only real_aff
assert_kernel_only row_nil
assert_kernel_only Term.eval_map

end
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.LeapGate.Jet
