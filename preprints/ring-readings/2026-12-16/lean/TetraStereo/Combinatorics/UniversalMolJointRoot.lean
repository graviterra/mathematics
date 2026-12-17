import TetraStereo.Combinatorics.UniversalMolJointPin
import TetraStereo.Combinatorics.UniversalMolJointUniMeter
import TetraStereo.Combinatorics.UniversalCellDecode

/-!
# A checked single real root for the entire pose

The packet contains only a rational coefficient list, a root index
and expressions with rational literals. The cost counts checking a
supplied packet. The checker verifies the pose without requiring
that the sender used a minimal field or supplied the weights.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Moment
open HexagonStrip Lens.Transport
open IntermediateField

variable {I : Type}

open Axis HexagonCage HexagonCage.Runtime Universal Universal.Cell Universal.Work
variable {n : ℕ} (cs : List (Constraint (Fin n))) (w : Word (Fin n) (Expr Unit))
    (r s : Expr Unit) (c : RootCode)

def rootM : Meter Bool :=
  ((decodeRootM c).both (uniFormulaM cs w r s) Formula.and).next (decideSatM [()])

theorem rootM_steps :
    (rootM cs w r s c).steps = decodeCost c + 2*n^2 + 4*n + 2*cs.length + 7 +
      work [()] ((decodeRoot c).and (uniFormula cs w r s)) := by
  simp only [rootM,Meter.next,Meter.both,decideSatM_steps,uniFormulaM_out,
    uniFormulaM_steps,(decodeRootM_spec c).2,decodeRootM_out]
  ring

theorem rootM_iff :
    (rootM cs w r s c).out = true ↔
      ∃ t, Represents c t ∧ (uniFormula cs w r s).Holds (fun _ => t) := by
  simp only [rootM,Meter.next,Meter.both,uniFormulaM_out,decodeRootM_out,decideSatM_out]
  rw [decideSat_iff _ _ (by simp)]
  constructor
  · rintro ⟨ρ,h⟩
    have e : ρ = fun _ => ρ () := by ext i; cases i; rfl
    rw [e] at h
    exact ⟨ρ (),(decodeRoot_iff _ _).mp h.1,h.2⟩
  rintro ⟨t,m,h⟩
  exact ⟨fun _ => t,(decodeRoot_iff _ _).mpr m,h⟩

theorem rootM_sound (ok : (rootM cs w r s c).out = true) :
    ∃! t, Represents c t ∧ Realizes cs (w.eval t).coords := by
  obtain ⟨t,rep,fit⟩ := (rootM_iff cs w r s c).mp ok
  obtain ⟨_,_,_,_,m⟩ := (uniFormula_iff cs w r s t).mp fit
  exact ⟨t,⟨rep,m⟩,fun _ h => h.1.unique rep⟩

def Replays (p : Fin n → V) : Prop :=
  ∃ (b : Word (Fin n) (Expr Unit)) (a f : Expr Unit) (code : RootCode) (t : ℝ),
    (rootM cs b a f code).out = true ∧ Represents code t ∧ Proper p (b.eval t).coords

theorem replays_iff (p : Fin n → V) :
    Replays cs p ↔ Realizes cs p ∧ ∀ i j, IsAlgebraic ℚ (sqTable p i j) := by
  rw [← pinnable_iff]
  constructor
  · rintro ⟨b,a,f,code,t,ok,h,pr⟩
    obtain ⟨u,rep,fit⟩ := (rootM_iff cs b a f code).mp ok
    obtain rfl := rep.unique h
    refine ⟨b,a,f,decodeRoot code,u,fun ρ => ?_,fit,pr⟩
    have e : ρ = fun _ => ρ () := by ext i; cases i; rfl
    rw [e]
    exact (decodeRoot_iff code (ρ ())).trans
      ⟨fun q => q.unique rep,fun eq => (congrArg (Represents code) eq).mpr rep⟩
  rintro ⟨b,a,f,g,t,hg,fit,pr⟩
  have sat : g.Sat := ⟨fun _ => t,(hg _).mpr rfl⟩
  obtain ⟨u,rep,ok⟩ := Choice.picks g sat
  have e : u = t := (hg _).mp ok
  subst u
  exact ⟨b,a,f,Choice.pickCode g,t,(rootM_iff cs b a f _).mpr ⟨t,rep,fit⟩,rep,pr⟩

theorem rootM_complete :
    (∃ b a f code, (rootM cs b a f code).out = true) ↔ ∃ p, Realizes cs p := by
  constructor
  · rintro ⟨b,a,f,code,ok⟩
    obtain ⟨_,⟨_,fit⟩,_⟩ := rootM_sound cs b a f code ok
    exact ⟨_,fit⟩
  intro sat
  obtain ⟨p,h⟩ := algebraic_solution cs sat
  obtain ⟨b,a,f,code,_,ok,_⟩ := (replays_iff cs p).mpr h
  exact ⟨b,a,f,code,ok⟩

assert_kernel_only rootM_steps
assert_kernel_only rootM_iff
assert_kernel_only rootM_sound
assert_kernel_only replays_iff
assert_kernel_only rootM_complete
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Moment
