import TetraStereo.Combinatorics.UniversalChoiceSlice
import TetraStereo.Combinatorics.UniversalChoiceLine

/-!
# Polynomial images and strict sign tests of a selected real root

A rank pin retains the chosen branch before elimination. Once the
input code has a witness, the output projection is a singleton even
when other roots would have yielded distinct polynomial values.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
open Universal Universal.Cell

def imageRow (c : RootCode) (u : Expr Unit) : Formula (Fin 2) :=
  (Choice.pin 1 c).and (.eq (.var 0) (u.rename (fun _ => 1)))

def imageFormula (c : RootCode) (u : Expr Unit) : Formula Unit :=
  (eliminate 1 (imageRow c u)).rename (fun _ => ())

theorem image_relation (c : RootCode) (u : Expr Unit) (s : ℝ) :
    (imageFormula c u).Holds (fun _ => s) ↔
      ∃ t : ℝ, Represents c t ∧ s = u.eval (fun _ => t) := by
  rw [imageFormula,Formula.holds_rename,eliminate_iff]
  apply exists_congr
  intro t
  simp [imageRow,Choice.pin_iff,Expr.eval_rename,Function.update,Function.comp_def]

theorem image_iff {c : RootCode} {t : ℝ} (h : Represents c t) (u : Expr Unit) (s : ℝ) :
    (imageFormula c u).Holds (fun _ => s) ↔ s = u.eval (fun _ => t) := by
  rw [image_relation]
  constructor
  · rintro ⟨v,hv,eq⟩
    rwa [← hv.unique h]
  exact fun eq => ⟨t,h,eq⟩

def image (c : RootCode) (u : Expr Unit) : RootCode := Choice.pickCode (imageFormula c u)

theorem image_spec {c : RootCode} {t : ℝ} (h : Represents c t) (u : Expr Unit) :
    Represents (image c u) (u.eval (fun _ => t)) := by
  have sat : (imageFormula c u).Sat :=
    ⟨fun _ => u.eval (fun _ => t),(image_iff h u _).mpr rfl⟩
  obtain ⟨s,pick,_⟩ := Choice.select_exists (imageFormula c u) sat
  have eq := (image_iff h u s).mp (Choice.select_holds _ s pick)
  exact eq ▸ Choice.pickCode_spec _ s pick

def positiveRow (c : RootCode) (u : Expr Unit) : Formula Unit :=
  (decodeRoot c).and (.lt 0 u)

def positive (c : RootCode) (u : Expr Unit) : Bool :=
  decideSat [()] (positiveRow c u)

theorem positive_relation (c : RootCode) (u : Expr Unit) :
    positive c u = true ↔ ∃ t : ℝ, Represents c t ∧ 0 < u.eval (fun _ => t) := by
  rw [positive,decideSat_iff _ _ (by simp)]
  have atValue (t : ℝ) : (positiveRow c u).Holds (fun _ => t) ↔
      Represents c t ∧ 0 < u.eval (fun _ => t) := by
    simp only [positiveRow,Formula.Holds,Expr.eval_ofNat,Nat.cast_zero]
    exact and_congr_left' (decodeRoot_iff _ _)
  constructor
  · rintro ⟨v,hv⟩
    have eq : v = fun _ => v () := by funext i; cases i; rfl
    rw [eq] at hv
    exact ⟨_,(atValue _).mp hv⟩
  rintro ⟨t,h⟩
  exact ⟨_,(atValue t).mpr h⟩

theorem positive_iff {c : RootCode} {t : ℝ} (h : Represents c t) (u : Expr Unit) :
    positive c u = true ↔ 0 < u.eval (fun _ => t) := by
  rw [positive_relation]
  constructor
  · rintro ⟨v,hv,lt⟩
    rwa [← hv.unique h]
  exact fun lt => ⟨t,h,lt⟩

assert_kernel_only image_relation
assert_kernel_only image_iff
assert_kernel_only image_spec
assert_kernel_only positive_relation
assert_kernel_only positive_iff

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
