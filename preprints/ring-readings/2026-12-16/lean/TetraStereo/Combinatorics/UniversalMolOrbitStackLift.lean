import TetraStereo.Combinatorics.UniversalMolOrbitStack
import TetraStereo.Combinatorics.UniversalMolOrbitRadicalFlip
import TetraStereo.Combinatorics.UniversalMolOrbitConjugate

/-! # Independent increments give one orbit of coordinates

A change of any subset of the increment signs comes from one
automorphism of the entire coordinate field. This also handles
translations accumulated over many layers.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Hinge.Stack
open HexagonStrip OrbitRadical
noncomputable section
variable {n : ℕ}

structure Free (r : Fin n → ℝ) : Prop where
  pos : ∀ i, 0 < r i
  sq : ∀ i, r i ^ 2 ∈ (⊥ : Subfield ℝ)
  full : ∀ u : Fin n → ℝ, (∀ i, u i = 1 ∨ u i = -1) →
    ∃ g : Aut ⊥ r, OrbitRadical.flip ⊥ r g = u

abbrev fieldOf (r : Fin n → ℝ) := (extension ⊥ r).toSubfield

def add (u v : Word n) : Word n := fun i => u i ^^ v i
def up (n : ℕ) : Word n := fun _ => false

theorem add_self (w : Word n) : add w w = up n := by funext i; simp [add,up]
theorem add_assoc_cancel (w v : Word n) : add (add w v) w = v := by
  funext i
  cases a : w i <;> cases b : v i <;> simp [add,a,b]

variable (r : Fin n → ℝ)

theorem root_mem (i : Fin n) : r i ∈ fieldOf r := (gen ⊥ r i).property

theorem step_mem (w : Word n) (i : Fin n) : step r w i ∈ fieldOf r := by
  unfold step
  split
  · exact (fieldOf r).neg_mem (root_mem r i)
  exact root_mem r i

theorem z_mem (w : Word n) (i : Fin (n+1)) : z r w i ∈ fieldOf r := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih => rw [z_succ]; exact (fieldOf r).add_mem ih (step_mem r w i)

theorem defined (w : Word n) : Defined (fieldOf r) (pose r w) := by
  rintro (_|⟨i,a⟩) k
  · fin_cases k <;> simp [pose,pin,Matrix.cons_val_two]
  fin_cases k
  · change x a ∈ _
    unfold x
    split <;> simp
  · change y a ∈ _
    unfold y
    split <;> simp
  exact z_mem r w i

variable {r} (h : Free r)
include h

theorem change_signs (u : Word n) :
    ∃ σ : fieldOf r →+* ℝ, ∀ w, conjugate σ (defined r w) = pose r (add u w) := by
  let sign : Fin n → ℝ := fun i => if u i then -1 else 1
  obtain ⟨g,hg⟩ := h.full sign (fun i => by unfold sign; split <;> simp)
  let σ : fieldOf r →+* ℝ := (extension ⊥ r).val.toRingHom.comp g.toRingHom
  have root (i : Fin n) : σ ⟨r i,root_mem r i⟩ = sign i * r i := by
    change (g (gen ⊥ r i) : ℝ) = _
    rw [flip_apply _ _ h.sq,hg]
  have one (w : Word n) (i : Fin n) :
      σ ⟨step r w i,step_mem r w i⟩ = step r (add u w) i := by
    by_cases e : w i = true
    · have a : (⟨step r w i,step_mem r w i⟩ : fieldOf r) = -⟨r i,root_mem r i⟩ :=
        Subtype.ext (by change step r w i = -r i; simp [step,e])
      rw [a,map_neg,root]
      cases b : u i <;> simp [sign,step,add,b,e]
    have a : (⟨step r w i,step_mem r w i⟩ : fieldOf r) = ⟨r i,root_mem r i⟩ :=
      Subtype.ext (by change step r w i = r i; simp [step,e])
    rw [a,root]
    cases b : u i <;> simp [sign,step,add,b,e]
  have all (w : Word n) (i : Fin (n+1)) :
      σ ⟨z r w i,z_mem r w i⟩ = z r (add u w) i := by
    induction i using Fin.induction with
    | zero =>
      rw [show (⟨z r w 0,z_mem r w 0⟩ : fieldOf r) = 0 from Subtype.ext (z_zero r w),
        map_zero,z_zero]
    | succ i ih =>
      have a : (⟨z r w i.succ,z_mem r w i.succ⟩ : fieldOf r) =
          ⟨z r w i.castSucc,z_mem r w i.castSucc⟩ + ⟨step r w i,step_mem r w i⟩ :=
        Subtype.ext (z_succ r w i)
      rw [a,map_add,ih,one,z_succ]
  refine ⟨σ,fun w => ?_⟩
  funext l
  ext k
  rcases l with _|⟨i,a⟩
  · fin_cases k
    · exact map_zero σ
    · exact map_zero σ
    exact (map_neg σ 1).trans (congrArg Neg.neg (map_one σ))
  fin_cases k
  · fin_cases a
    · exact map_zero σ
    · exact map_one σ
    exact map_zero σ
  · fin_cases a
    · exact map_zero σ
    · exact map_zero σ
    exact map_one σ
  exact all w i

theorem exchange (w v : Word n) :
    ∃ σ : fieldOf r →+* ℝ, conjugate σ (defined r w) = pose r v := by
  obtain ⟨σ,e⟩ := change_signs h (add w v)
  exact ⟨σ,by rw [e,add_assoc_cancel]⟩

assert_kernel_only change_signs
assert_kernel_only exchange
end
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Hinge.Stack
