import TetraStereo.Combinatorics.CubicLine
import TetraStereo.Combinatorics.InteriorProject
import TetraStereo.Combinatorics.LiftSectionClasses

/-! # Contraction of a lifted quartic, then projection onto four coordinates -/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {F G A B : Finset (Fin n)}
  {q r s : Fin 5 → ℤ}

abbrev Form5 := Option (Fin 5) → ℚ
abbrev Quartic5 := Tests 5 → ℚ
abbrev Cubic5 := Sym (Option (Fin 5)) 3 → ℚ

noncomputable def valueAt (x : Fin 5 → ℤ) : Form5 →ₗ[ℚ] ℚ where
  toFun f := f none + ∑ j, f (some j) * (x j : ℚ)
  map_add' f g := by simp only [Pi.add_apply,add_mul,sum_add_distrib];ring
  map_smul' c f := by simp [mul_add,mul_sum,mul_assoc]

def prepend5 (j : Option (Fin 5)) (l : Sym (Option (Fin 5)) 3) : Tests 5 :=
  ⟨j ::ₘ l.val,by simp⟩

noncomputable def contract (T : Quartic5) : Form5 →ₗ[ℚ] Cubic5 where
  toFun f l := ∑ j, f j * T (prepend5 j l)
  map_add' f g := by ext; simp [add_mul,sum_add_distrib]
  map_smul' c f := by ext; simp [mul_add,mul_sum,mul_assoc]

noncomputable def lowerSlot (f : Form5) : Quartic5 →ₗ[ℚ] Cubic5 where
  toFun T := contract T f
  map_add' T U := by ext; simp [contract,mul_add,sum_add_distrib]
  map_smul' c T := by ext; simp [contract,mul_add,mul_sum,mul_left_comm]

def cubicAt (x : Fin 5 → ℤ) (l : Sym (Option (Fin 5)) 3) : ℚ :=
  ((l.val.map (fun j => j.elim 1 x)).prod : ℤ)

theorem lower_column (f : Form5) (x : Fin 5 → ℤ) :
    lowerSlot f (rationalColumn x) = valueAt x f • cubicAt x := by
  funext l
  change ∑ j, f j * rationalColumn x (prepend5 j l) = _
  rw [Fintype.sum_option]
  simp [rationalColumn,prepend5,cubicAt,valueAt,add_mul,sum_mul,mul_assoc]

def cubicIndex (k : Fin 5) (l : Tests 4) : Sym (Option (Fin 5)) 3 :=
  ⟨l.val.map (Option.map k.succAbove),by simp⟩

theorem cubic_proj (k : Fin 5) (x : Fin 5 → ℤ) (l : Tests 4) :
    cubicAt x (cubicIndex k l) = rationalColumn (omitCoord k x) l := by
  have eq : (fun i : Option (Fin 5) => i.elim 1 x) ∘ Option.map k.succAbove =
      fun j : Option (Fin 4) => j.elim 1 (omitCoord k x) := by
    funext i;cases i <;> rfl
  simp only [cubicAt,cubicIndex,rationalColumn,Multiset.map_map,eq]

noncomputable def markWeight (b : Fin 5 → Row (Fin n)) (F : Finset (Fin n)) (q : Fin 5 → ℤ)
    (c : Fin n → ℚ) (f : Form5) (j : Option ↥F) : ℚ :=
  j.elim (valueAt q f) (fun i => c i.val * valueAt (fun l => b l i.val) f)

theorem mark_contract {c : Fin n → ℚ} {T : Quartic5}
    (off : ∀ i, i ∉ F → c i = 0)
    (lift : T = rationalColumn q + ∑ i, c i • vertexColumn b i)
    (f : Form5) (van : contract T f = 0) (k : Fin 5) :
    CubicRel (fun i : ↥F => omitCoord k (fun j => b j i.val))
      (omitCoord k q) (markWeight b F q c f) := by
  have e : lowerSlot f T = 0 := van
  rw [lift,map_add,lower_column,map_sum] at e
  have eq := on_support F (fun i => lowerSlot f (c i • vertexColumn b i))
    (fun i hi => by simp [off i hi])
  rw [←eq] at e
  unfold CubicRel
  funext l
  simpa only [vertexColumn,map_smul,lower_column,smul_smul,Pi.add_apply,sum_apply,
    Pi.smul_apply,cubic_proj,markWeight,Option.elim_none,Option.elim_some,Pi.zero_apply]
    using congrFun e (cubicIndex k l)

assert_kernel_only lower_column
assert_kernel_only mark_contract
end Zakharov.Lattice
