import TetraStereo.Combinatorics.UniversalMolJointOne

/-!
# Which individual poses have exact one-variable certificates?

The extra formula uses rational literals and must isolate the value
of the parameter. It is independent of the polynomial decoder.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Moment
open HexagonStrip Lens.Transport
open IntermediateField

variable {I : Type}

open Axis HexagonCage Universal

theorem algebraic_pin {g : Formula Unit} {t : ℝ}
    (h : ∀ ρ, g.Holds ρ ↔ ρ () = t) : IsAlgebraic ℚ t := by
  have sat : g.Sat := ⟨fun _ => t,(h _).mpr rfl⟩
  obtain ⟨_,_,⟨x,hx,_⟩,all⟩ := (Choice.extract_exact (xs := [()]) (by simp) g).mp sat
  exact ((h x).mp (all x hx).1) ▸ (all x hx).2 ()

theorem eval_in (t : ℝ) (e : Expr Unit) :
    e.eval (fun _ => t) ∈ adjoin ℚ {t} := by
  let F := adjoin ℚ {t}
  induction e with
  | var _ => exact mem_adjoin_simple_self ℚ t
  | rat r => exact F.algebraMap_mem r
  | add _ _ x y => exact F.add_mem x y
  | sub _ _ x y => exact F.sub_mem x y
  | mul _ _ x y => exact F.mul_mem x y

theorem program_field {p : I → V} (w : Word I (Expr Unit)) (t : ℝ)
    (hd : 0 < (w.eval t).d) (hh : 0 < (w.eval t).h)
    (pr : Proper p (w.eval t).coords) : Carries p (adjoin ℚ {t}) :=
  ⟨w.eval t,hd,hh,⟨eval_in t _,eval_in t _,fun _ => eval_in t _,
    fun _ => eval_in t _,fun _ => eval_in t _⟩,pr⟩

theorem program_divisibility {p : I → V} {t : ℝ} (h : Generates p t)
    (w : Word I (Expr Unit)) (u : ℝ)
    (hd : 0 < (w.eval u).d) (hh : 0 < (w.eval u).h)
    (pr : Proper p (w.eval u).coords) :
    Module.finrank ℚ (adjoin ℚ {t}) ∣ Module.finrank ℚ (adjoin ℚ {u}) :=
  h.divides (program_field w u hd hh pr)

variable {n : ℕ} (cs : List (Constraint (Fin n)))

def Pinnable (p : Fin n → V) : Prop :=
  ∃ (w : Word (Fin n) (Expr Unit)) (r s : Expr Unit) (g : Formula Unit) (t : ℝ),
    (∀ ρ, g.Holds ρ ↔ ρ () = t) ∧
    (uniFormula cs w r s).Holds (fun _ => t) ∧ Proper p (w.eval t).coords

theorem pinnable_iff (p : Fin n → V) :
    Pinnable cs p ↔ Realizes cs p ∧ ∀ i j, IsAlgebraic ℚ (sqTable p i j) := by
  constructor
  · rintro ⟨w,r,s,g,t,hg,ok,pr⟩
    obtain ⟨hd,hh,_,_,fit⟩ := (uniFormula_iff cs w r s t).mp ok
    have sub : adjoin ℚ {t} ≤ algebraicClosure ℚ ℝ :=
      adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
        (mem_algebraicClosure_iff.mpr (algebraic_pin hg)))
    have inv := (written_iff _ p).mp (program_field w t hd hh pr)
    exact ⟨(transport_pose pr cs).mpr fit,fun i j => mem_algebraicClosure_iff.mp (sub (inv.1 i j))⟩
  rintro ⟨hp,alg⟩
  obtain ⟨t,w,r,s,g,_,_,_,_,pr,hg,ok⟩ := from_algebraic cs hp alg
  exact ⟨w,r,s,g,t,hg,ok,pr⟩

assert_kernel_only algebraic_pin
assert_kernel_only eval_in
assert_kernel_only program_field
assert_kernel_only program_divisibility
assert_kernel_only pinnable_iff
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Moment
