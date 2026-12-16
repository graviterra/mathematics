import TetraStereo.Combinatorics.UniversalFiberSignBasic

/-! # Affine networks of bounded square tests

A network consists only of rational affine expressions, comparisons,
independent occurrences of one fixed binary relation, conjunction, and
existentially bound real wires. A fresh wire extends the variable set
by one point. No multiplication constructor occurs in the target.
-/
namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Circuit

def Spec (G : ℝ → ℝ → Prop) : Prop :=
  ∀ x y : ℝ, G x y ↔ (-1/4 ≤ x ∧ x ≤ 1/4) ∧ y = x^2

inductive Aff (ι : Type) where
  | var (i : ι)
  | const (q : ℚ)
  | add (a b : Aff ι)
  | scale (q : ℚ) (a : Aff ι)

inductive Test where
  | eq
  | le
  | lt

def Test.check : Test → ℝ → ℝ → Prop
  | .eq => Eq
  | .le => (· ≤ ·)
  | .lt => (· < ·)

inductive Net : Type → Type 1 where
  | gate {ι : Type} (x y : Aff ι) : Net ι
  | test {ι : Type} (r : Test) (x y : Aff ι) : Net ι
  | both {ι : Type} (a b : Net ι) : Net ι
  | fresh {ι : Type} (body : Net (Option ι)) : Net ι

variable {ι : Type}

noncomputable def Aff.val (w : ι → ℝ) : Aff ι → ℝ
  | .var i => w i
  | .const q => q
  | .add a b => a.val w + b.val w
  | .scale q a => q * a.val w

def extend (w : ι → ℝ) (a : ℝ) : Option ι → ℝ
  | none => a
  | some i => w i

def Net.Sat (G : ℝ → ℝ → Prop) : {ι : Type} → (ι → ℝ) → Net ι → Prop
  | _,w,.gate x y => G (x.val w) (y.val w)
  | _,w,.test r x y => r.check (x.val w) (y.val w)
  | _,w,.both a b => a.Sat G w ∧ b.Sat G w
  | _,w,.fresh body => ∃ x, body.Sat G (extend w x)

def Net.count : {ι : Type} → Net ι → ℕ
  | _,.gate _ _ => 1
  | _,.test _ _ _ => 0
  | _,.both a b => a.count + b.count
  | _,.fresh body => body.count

def Aff.lift : Aff ι → Aff (Option ι)
  | .var i => .var (some i)
  | .const q => .const q
  | .add a b => .add a.lift b.lift
  | .scale q a => .scale q a.lift

@[simp] theorem Aff.lift_val (w : ι → ℝ) (x : ℝ) (a : Aff ι) :
    a.lift.val (extend w x) = a.val w := by
  induction a <;> simp_all [lift,val,extend]

/-- Bind two new wires. The arguments are formal variables. -/
def two (k : Aff (Option (Option ι)) → Aff (Option (Option ι)) → Net (Option (Option ι))) :
    Net ι :=
  .fresh (.fresh (k (.var (some none)) (.var none)))

def product (a b c : Aff ι) : Net ι :=
  two fun u v =>
    .both (.gate (.scale (1/8) (.add a.lift.lift b.lift.lift)) u)
      (.both (.gate (.scale (1/8) (.add a.lift.lift (.scale (-1) b.lift.lift))) v)
        (.test .eq c.lift.lift (.scale 16 (.add u (.scale (-1) v)))))

def balance (a b c s : Aff ι) : Net ι :=
  .fresh (.both (product a.lift b.lift (.var none)) (product c.lift s.lift (.var none)))

theorem balance_count (a b c s : Aff ι) :
    (balance a b c s).count = 4 := by
  simp [balance,product,two,Net.count]

variable {G : ℝ → ℝ → Prop} {w : ι → ℝ} {a b c s : Aff ι}

theorem product_iff (h : Spec G) : (product a b c).Sat G w ↔
    ((-1/4 ≤ (a.val w + b.val w)/8 ∧ (a.val w + b.val w)/8 ≤ 1/4) ∧
      (-1/4 ≤ (a.val w - b.val w)/8 ∧ (a.val w - b.val w)/8 ≤ 1/4)) ∧
    c.val w = a.val w * b.val w := by
  unfold Spec at h
  simp only [product,two,Net.Sat,Aff.val,Aff.lift_val,extend,Test.check,h]
  push_cast
  rw [show (1:ℝ)/8*(a.val w + b.val w) = (a.val w + b.val w)/8 by ring,
    show (1:ℝ)/8*(a.val w + -1*b.val w) = (a.val w - b.val w)/8 by ring]
  constructor
  · rintro ⟨⟨l,_⟩,⟨r,_⟩,e⟩
    exact ⟨⟨l,r⟩,by rw [e]; ring⟩
  rintro ⟨⟨l,r⟩,e⟩
  exact ⟨⟨l,rfl⟩,⟨r,rfl⟩,by rw [e]; ring⟩

theorem product_of_bound (h : Spec G) (ha : |a.val w| ≤ 1) (hb : |b.val w| ≤ 1)
    (hc : c.val w = a.val w * b.val w) : (product a b c).Sat G w := by
  rw [abs_le] at ha hb
  exact (product_iff h).mpr ⟨by constructor <;> constructor <;> linarith,hc⟩

theorem balance_sound (h : Spec G) (e : (balance a b c s).Sat G w) :
    a.val w * b.val w = c.val w * s.val w := by
  simp only [balance,Net.Sat,product_iff h,Aff.lift_val,Aff.val,extend] at e
  obtain ⟨_,⟨_,p⟩,_,q⟩ := e
  exact p.symm.trans q

theorem balance_complete (h : Spec G) (ha : |a.val w| ≤ 1) (hb : |b.val w| ≤ 1)
    (hc : |c.val w| ≤ 1) (hs : |s.val w| ≤ 1)
    (e : a.val w * b.val w = c.val w * s.val w) : (balance a b c s).Sat G w := by
  rw [balance,Net.Sat]
  refine ⟨a.val w * b.val w,?_⟩
  rw [Net.Sat]
  constructor
  · exact product_of_bound h (by simpa only [Aff.lift_val] using ha)
      (by simpa only [Aff.lift_val] using hb) (by simp [Aff.val,extend])
  · exact product_of_bound h (by simpa only [Aff.lift_val] using hc)
      (by simpa only [Aff.lift_val] using hs) (by simpa [Aff.val,extend] using e)

assert_kernel_only balance_count
assert_kernel_only product_iff
assert_kernel_only balance_sound
assert_kernel_only balance_complete
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Circuit
