import TetraStereo.Combinatorics.UniversalFiberBounds
import TetraStereo.Combinatorics.UniversalPatchRat

/-! # Eliminating affine tolerances without changing the angular degree

A row tests a rational quadratic form in the direction plus a rational
linear combination of free scalar parameters. Elimination combines the
forms only by rational scaling and addition. Strictness propagates by OR.
-/
namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.FM
open HexagonStrip
open scoped InnerProductSpace

inductive Form where
  | norm
  | sq (a : Q)
  | scale (k : ℚ) (p : Form)
  | add (p q : Form)

noncomputable def Form.val (v : V) : Form → ℝ
  | .norm => ‖v‖^2
  | .sq a => ⟪lift a,v⟫_ℝ^2
  | .scale k p => k * p.val v
  | .add p q => p.val v + q.val v

theorem Form.hom (p : Form) (v : V) (h : ℝ) : p.val (h • v) = h^2 * p.val v := by
  induction p with
  | norm => rw [val,val,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  | sq => rw [val,val,real_inner_smul_right,mul_pow]
  | scale k p ih => rw [val,val,ih]; ring
  | add p q ih jh => rw [val,val,ih,jh,mul_add]

structure Cut (n : ℕ) where
  form : Form
  a : Fin n → ℚ
  strict : Bool

variable {n : ℕ}

noncomputable def Cut.value (r : Cut n) (v : V) (t : Fin n → ℝ) : ℝ :=
  r.form.val v + ∑ i, (r.a i : ℝ) * t i

def Fits (L : List (Cut n)) (v : V) (t : Fin n → ℝ) :=
  ∀ r ∈ L, Rel r.strict 0 (r.value v t)

def trim (r : Cut (n+1)) : Cut n := ⟨r.form,fun i => r.a i.succ,r.strict⟩

def edge (r : Cut (n+1)) : Cut n :=
  ⟨.scale (-(r.a 0)⁻¹) r.form,fun i => -(r.a 0)⁻¹ * r.a i.succ,r.strict⟩

def compareEdges (r s : Cut (n+1)) : Cut n :=
  ⟨.add (edge s).form (.scale (-1) (edge r).form),
    fun i => (edge s).a i - (edge r).a i,r.strict || s.strict⟩

def positive (L : List (Cut (n+1))) := L.filter fun r => decide (0 < r.a 0)
def negative (L : List (Cut (n+1))) := L.filter fun r => decide (r.a 0 < 0)
def project (L : List (Cut (n+1))) : List (Cut n) :=
  ((L.filter fun r => decide (r.a 0 = 0)).map trim) ++
    (positive L).flatMap fun r => (negative L).map (compareEdges r)

variable (v : V) (t : Fin n → ℝ) (x : ℝ)

theorem head_eq (r : Cut (n+1)) :
    r.value v (Fin.cons x t) = (r.a 0:ℝ) * x + (trim r).value v t := by
  simp only [Cut.value,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,trim]
  ring

theorem edge_eq (r : Cut (n+1)) :
    (edge r).value v t = -(trim r).value v t / (r.a 0:ℝ) := by
  simp only [Cut.value,edge,Form.val,trim,Rat.cast_mul,Rat.cast_neg,Rat.cast_inv,
    mul_assoc,← Finset.mul_sum]
  ring

theorem cmp_eq (r s : Cut (n+1)) :
    Rel (compareEdges r s).strict 0 ((compareEdges r s).value v t) ↔
    Rel (r.strict || s.strict) ((edge r).value v t) ((edge s).value v t) := by
  simp only [Cut.value,compareEdges,Form.val,Rat.cast_sub,Rat.cast_neg,
    Rat.cast_one,sub_mul,Finset.sum_sub_distrib]
  unfold Rel
  split <;> constructor <;> intro h <;> linarith only [h]

theorem lower_iff (r : Cut (n+1)) (h : 0 < r.a 0) :
    Rel r.strict 0 (r.value v (Fin.cons x t)) ↔ Rel r.strict ((edge r).value v t) x := by
  have a : 0 < (r.a 0:ℝ) := by exact_mod_cast h
  rw [head_eq,edge_eq]
  unfold Rel
  split
  · rw [div_lt_iff₀ a,mul_comm x]; constructor <;> intro h <;> linarith
  rw [div_le_iff₀ a,mul_comm x]; constructor <;> intro h <;> linarith

theorem upper_iff (r : Cut (n+1)) (h : r.a 0 < 0) :
    Rel r.strict 0 (r.value v (Fin.cons x t)) ↔ Rel r.strict x ((edge r).value v t) := by
  have a : (r.a 0:ℝ) < 0 := by exact_mod_cast h
  rw [head_eq,edge_eq]
  unfold Rel
  split
  · rw [lt_div_iff_of_neg a,mul_comm x]; constructor <;> intro h <;> linarith
  rw [le_div_iff_of_neg a,mul_comm x]; constructor <;> intro h <;> linarith

theorem project_iff (L : List (Cut (n+1))) :
    Fits (project L) v t ↔
      (∀ r ∈ L, r.a 0 = 0 → Rel r.strict 0 ((trim r).value v t)) ∧
      ∀ r ∈ positive L, ∀ s ∈ negative L,
        Rel (r.strict || s.strict) ((edge r).value v t) ((edge s).value v t) := by
  simp only [Fits,project,List.forall_mem_append,List.forall_mem_map,
    List.forall_mem_flatMap,cmp_eq,List.mem_filter,decide_eq_true_eq,and_imp]
  rfl

theorem forward (L : List (Cut (n+1))) (h : Fits L v (Fin.cons x t)) :
    Fits (project L) v t := by
  rw [project_iff]
  refine ⟨fun r hr e => ?_,fun r hr s hs => ?_⟩
  · simpa only [head_eq,e,Rat.cast_zero,zero_mul,zero_add] using h r hr
  simp only [positive,negative,List.mem_filter,decide_eq_true_eq] at hr hs
  exact ((lower_iff v t x r hr.2).mp (h r hr.1)).trans
    ((upper_iff v t x s hs.2).mp (h s hs.1))

theorem backward (L : List (Cut (n+1))) (h : Fits (project L) v t)
    (K : Subfield ℝ) (field : ∀ r ∈ L, (edge r).value v t ∈ K) :
    ∃ y ∈ K, Fits L v (Fin.cons y t) := by
  obtain ⟨zero,cmp⟩ := (project_iff v t L).mp h
  have both : ∀ r ∈ positive L ++ negative L, (edge r).value v t ∈ K := by
    intro r hr
    simp only [List.mem_append,positive,negative,List.mem_filter] at hr
    exact field r (hr.elim And.left And.left)
  obtain ⟨y,hy,lo,hi⟩ := bridge _ _ (fun r => (edge r).value v t) Cut.strict K both cmp
  refine ⟨y,hy,fun r hr => ?_⟩
  rcases lt_trichotomy (r.a 0) 0 with a|a|a
  · exact (upper_iff v t y r a).mpr (hi r (by simp [negative,hr,a]))
  · simpa only [head_eq,a,Rat.cast_zero,zero_mul,zero_add] using zero r hr a
  exact (lower_iff v t y r a).mpr (lo r (by simp [positive,hr,a]))

assert_kernel_only Form.hom
assert_kernel_only forward
assert_kernel_only backward
end TetraStereo.Combinatorics.Universal.Patch.Fiber.FM
