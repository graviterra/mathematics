import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorShearExact

/-!
# Closed kinetic-budget reports on the punctured configuration space

Forces and potentials are represented by ambient functions. Their values outside Ω
are never sampled or differentiated. Both reported positions live in Ω
and a witness is an entire collision-free trajectory.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Punctured

open Set Filter
open scoped Topology InnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {U V : X → ℝ} {F G : X → X} {q v : ℝ → X} {L M : Set ℝ} {h : ℝ}

variable {Ω : Set X}

abbrev puncture {X : Type} [Zero X] : Set X := {x | x ≠ 0}

def WorkOn (Ω : Set X) (F : X → X) (U : X → ℝ) : Prop :=
  ∀ x ∈ Ω, HasFDerivAt U (innerSL ℝ (-F x)) x

def Clear (Ω : Set X) (F : X → X) (q v : ℝ → X) : Prop := Motion F q v ∧ ∀ t, q t ∈ Ω

def spectrum (Ω : Set X) (F : X → X) (L : Set ℝ) : Spectrum Ω := fun x y =>
  {k | ∃ q v t, Clear Ω F q v ∧ t ∈ L ∧ q 0 = x.val ∧ q t = y.val ∧ kinetic (v 0) = k}

def reports (Ω : Set X) (F : X → X) (L : Set ℝ) := closure (possible (spectrum Ω F L))

def fixed (Ω : Set X) (F : X → X) (U : X → ℝ) (h : ℝ) :=
  ∀ q v, Clear Ω F q v → U (q h) = U (q 0)

theorem WorkOn.minus (hu : WorkOn Ω F U) (hv : WorkOn Ω G V) :
    WorkOn Ω (F - G) (U - V) := by
  intro x hx
  have e : -(F - G) x = -F x - -G x := by simp only [Pi.sub_apply]; abel
  rw [e,map_sub]
  exact (hu x hx).sub (hv x hx)

theorem WorkOn.continuous (hu : WorkOn Ω F U) : Continuous (fun x : Ω => U x.val) :=
  continuous_iff_continuousAt.mpr fun x =>
    (hu x.val x.property).continuousAt.comp continuous_subtype_val.continuousAt

theorem Clear.energy (m : Clear Ω F q v) (hu : WorkOn Ω F U) (s t : ℝ) :
    kinetic (v t) + U (q t) = kinetic (v s) + U (q s) := by
  have hz (r : ℝ) : HasDerivAt (fun a => kinetic (v a) + U (q a)) 0 r := by
    convert ((m.1.velocity r).norm_sq.div_const 2).add
      ((hu (q r) (m.2 r)).comp_hasDerivAt r (m.1.position r)) using 1
    simp only [innerSL_apply_apply,inner_neg_right,real_inner_comm (v r)]
    ring
  exact is_const_of_deriv_eq_zero (fun r => (hz r).differentiableAt)
    (fun r => (hz r).deriv) t s

theorem nonneg (x y : Ω) (k : ℝ) (hk : k ∈ spectrum Ω F L x y) : 0 ≤ k := by
  obtain ⟨q,v,t,_,_,_,_,rfl⟩ := hk
  unfold kinetic
  positivity

theorem WorkOn.reverse (hu : WorkOn Ω F U) (L : Set ℝ) :
    Reversible (spectrum Ω F L) (fun x => U x.val) := by
  constructor
  · exact fun x y => ⟨0,fun k hk => nonneg x y k hk⟩
  · rintro x y _ ⟨q,v,t,m,ht,hx,hy,rfl⟩
    refine ⟨_,_,t,⟨m.1.reverse t,fun r => m.2 (t-r)⟩,ht,by simpa using hy,by simpa using hx,?_⟩
    have e := m.energy hu 0 t
    rw [hx,hy] at e
    simp only [sub_zero,kinetic,norm_neg] at *
    linarith only [e]

theorem WorkOn.limit (hu : WorkOn Ω F U) (L : Set ℝ) :
    Reversible (Passage.limit (spectrum Ω F L)) (fun x => U x.val) :=
  (hu.reverse L).limit hu.continuous nonneg

/-- The test only requires reversal on the observed support. -/
theorem WorkOn.test (hu : WorkOn Ω F U) (hv : WorkOn Ω G V) (hl : h ∈ closure L)
    (hr : Reversible (Passage.limit (spectrum Ω F L)) (fun x => V x.val)) :
    fixed Ω F (U - V) h := by
  intro q v m
  have cq : Continuous q := continuous_iff_continuousAt.mpr fun t => (m.1.position t).continuousAt
  have cw : Continuous (fun t => (U-V) (q t)) := continuous_iff_continuousAt.mpr fun t =>
    (hu.minus hv _ (m.2 t)).continuousAt.comp cq.continuousAt
  apply closure_minimal _ (isClosed_eq cw (continuous_const (y := (U-V) (q 0)))) hl
  intro t ht
  have e : Edge (spectrum Ω F L) ⟨q 0,m.2 0⟩ ⟨q t,m.2 t⟩ := ⟨_,q,v,t,m,ht,rfl,rfl,rfl⟩
  exact ((hu.limit L).gauge.mp hr) _ _ e.limit

theorem WorkOn.learn (hu : WorkOn Ω F U) (hv : WorkOn Ω G V) (hl : h ∈ closure L)
    (he : reports Ω F L = reports Ω G M) : fixed Ω F (U - V) h := by
  have eq : Passage.limit (spectrum Ω F L) = Passage.limit (spectrum Ω G M) := by
    unfold reports at he
    unfold Passage.limit
    rw [he]
  exact hu.test hv hl (eq.symm ▸ hv.limit M)

assert_kernel_only WorkOn.minus
assert_kernel_only WorkOn.continuous
assert_kernel_only Clear.energy
assert_kernel_only nonneg
assert_kernel_only WorkOn.reverse
assert_kernel_only WorkOn.limit
assert_kernel_only WorkOn.test
assert_kernel_only WorkOn.learn

end TetraStereo.Engine.RingSaddle.Passage.Punctured
end
