import TetraStereo.Gaussian.MatrixSlotsRelative
import TetraStereo.Gaussian.HatFunctions

/-!
# Graviterra — a finite companion detects every algebraic element

The converse uses a shift together with one coefficient equation on
its output. The bottom predicate is zero. All tests are invariant
under arithmetic preservers whenever their coefficients are central.
-/

noncomputable section
namespace Graviterra.MatrixSlots.Fixed
open Hat Function ScalarTable ScalarTerms

variable {S : Hat.System} {D : Old (Space S)} {K L : Type} [Field L]
  {g : L →+* AddMonoid.End (Space S)} {n : ℕ}

def zeroGuard {J : Type} [Fintype J] (D : Old (Space S)) :
    Guard D ({0} : Set (J → Space S)) := by
  refine ⟨bot_has (ambient S).alg,?_⟩
  rintro Z _ _ _ rfl
  exact funext fun _ => Z.map_zero

def advance (i : Fin n) (b : Bool) : Fin (n+1) ⊕ Fin (n+1) :=
  if b then .inl i.succ else .inr i.castSucc

def control (g : L →+* AddMonoid.End (Space S)) (c : Fin (n+1) → L) :
    (Fin (n+1) ⊕ Fin (n+1) → Space S) →+ (Unit → Space S) :=
  weighted (g ∘ c) fun i _ => .inr i

def detector (g : L →+* AddMonoid.End (Space S)) (c : Fin (n+1) → L) :=
  {w : Fin (n+1) ⊕ Fin (n+1) → Space S |
    ∀ i : Fin n, w (.inr i.castSucc) = w (.inl i.succ)} ∩
    (control g c ⁻¹' {0})

variable {c : Fin (n+1) → L} {x : L}

lemma guarded_detector (central : ∀ i, Central (ambient S) (g (c i))) :
    Guard D (detector g c) := by
  have eq : Guard D {v : Bool → Space S | v false = v true} :=
    ⟨(ambient S).alg.diag,fun Z _ _ _ h => congrArg Z h⟩
  have m : Map D (control g c) :=
    central_row (T := g ∘ c) central (fun i (_ : Unit) => Sum.inr i)
  exact (Guard.all (Y := fun i : Fin n =>
    {w : Fin (n+1) ⊕ Fin (n+1) → Space S | w (.inr i.castSucc) = w (.inl i.succ)})
    (fun i => eq.pull (advance i))).cap (m.preimage (zeroGuard D))

lemma detector_relation (central : ∀ i, Central (ambient S) (g (c i)))
    (top : c (Fin.last n) ≠ 0) :
    Relation D {0} (detector g c) := by
  have h := guarded_detector (D := D) central
  refine ⟨zeroGuard D,h,?_,?_⟩
  · rintro _ rfl _ rfl
    have e : Sum.elim (0 : Fin (n+1) → Space S) (0 : Fin (n+1) → Space S) = 0 :=
      funext fun j => by cases j <;> rfl
    rw [e]
    exact (ambient S).zero h.arithmetic
  rintro _ rfl y hy
  have z (i : Fin n) : y i.castSucc = 0 := hy.1 i
  have b := congrFun (show control g c (Sum.elim 0 y) = 0 from hy.2) ()
  rw [control,weighted_at,Fin.sum_univ_castSucc] at b
  change (∑ i : Fin n, g (c i.castSucc) (y i.castSucc)) +
    g (c (Fin.last n)) (y (Fin.last n)) = 0 at b
  simp only [z,_root_.map_zero,Finset.sum_const_zero,zero_add] at b
  have v : y (Fin.last n) = 0 := by
    have d : (g (c (Fin.last n))⁻¹ * g (c (Fin.last n))) (y (Fin.last n)) = 0 :=
      (congrArg (g (c (Fin.last n))⁻¹) b).trans (AddMonoidHom.map_zero _)
    rw [← map_mul,inv_mul_cancel₀ top,map_one] at d
    exact d
  exact funext fun i => Fin.lastCases (motive := fun a => y a = 0) v z i

#print axioms guarded_detector
#print axioms detector_relation

lemma detected (g : L →+* AddMonoid.End (Space S)) (h : value c x = 0) :
    solution (detector g c) (g x) ≠ {0} := by
  letI := space_nontrivial S
  obtain ⟨w,hw⟩ := exists_ne (0 : Space S)
  let v : Fin (n+1) → Space S := fun i => g (x^i.val) w
  have hv : v ∈ solution (detector g c) (g x) := by
    refine ⟨?_,?_⟩
    · intro i
      change (g x * g (x^i.val)) w = g (x^(i.val+1)) w
      rw [← map_mul,pow_succ']
    change control g c (Sum.elim v (g x ∘ v)) = 0
    funext j
    rw [control,weighted_at]
    have hz : g (value c x * x) w = 0 := by rw [h,zero_mul,_root_.map_zero]; rfl
    rw [value,Finset.sum_mul,map_sum,Shear.OrbitTest.sum_eval] at hz
    refine Eq.trans ?_ hz
    apply Finset.sum_congr rfl
    intro i _
    change (g (c i) * (g x * g (x^i.val))) w = _
    rw [← map_mul,← map_mul,mul_comm x (x^i.val),← mul_assoc]
  intro e
  rw [e] at hv
  have z : g (x^0) w = 0 := congrFun hv 0
  rw [pow_zero,map_one] at z
  exact hw z

open Polynomial
variable [Field K] [Algebra K L]

def Separated (D : Old (Space S)) (X : AddMonoid.End (Space S)) : Prop :=
  ∀ {J : Type} [Fintype J] {Q : Set (J → Space S)} {R : Set (J ⊕ J → Space S)},
    Relation D Q R → solution R X = Q

theorem necessary (hc : ∀ a, Central (ambient S) (g (algebraMap K L a)))
    (h : Separated D (g x)) : Transcendental K x := by
  rintro ⟨p,hp,e⟩
  let c : Fin (p.natDegree+1) → L := fun j => algebraMap K L (p.coeff j.val)
  have top : c (Fin.last p.natDegree) ≠ 0 :=
    (map_ne_zero (algebraMap K L)).mpr (leadingCoeff_ne_zero.mpr hp)
  have zero : value c x = 0 := by
    rw [aeval_eq_sum_range,← Fin.sum_univ_eq_sum_range] at e
    simpa only [value,c,Algebra.smul_def] using e
  exact detected g zero (h (detector_relation (fun i => hc _) top))

#print axioms detected
#print axioms necessary

end Graviterra.MatrixSlots.Fixed
