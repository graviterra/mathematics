import TetraStereo.Gaussian.MatrixSlotsUnits
import TetraStereo.Gaussian.MatrixSlotsCard
import TetraStereo.Gaussian.ScalarAlgebraic

/-!
# Graviterra — a simultaneous supply on the Gaussian function model

Use any injectively indexed subfamily of the branch systems. Inside
every subring containing them, every represented base field commuting
with these systems extends through any given algebraic field extension.
The supply and extended field live in the original endomorphism ring.
-/

noncomputable section
namespace Graviterra.MatrixSlots

open Hat Shear

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop)

variable {K : Type} [Field K]

def Ready (f : K →+* AddMonoid.End (Hat.Space (gaussian I u hu))) (p : Branch ↪ Branch) : Prop :=
  ∀ a k i j x, entry I u hu (p a) k i j * f x = f x * entry I u hu (p a) k i j

set_option synthInstance.maxHeartbeats 100000 in
def units (f : K →+* AddMonoid.End (Hat.Space (gaussian I u hu))) (a : Branch)
    (hs : ∀ k i j x, entry I u hu a k i j * f x = f x * entry I u hu a k i j)
    (n : ℕ) (h : 0 < n) : ScalarMatrices.System (R := K)
      (A := AddMonoid.End (Hat.Space (gaussian I u hu))) f (Fin n) := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl _ h)
  | succ k => exact {
      e := entry I u hu a k
      prod := product I u hu a k
      unit := unit I u hu a k
      central := fun x i j => hs k i j x }

def supply (f : K →+* AddMonoid.End (Hat.Space (gaussian I u hu))) (p : Branch ↪ Branch) (hs : Ready I u hu f p)
    (P : Subring (AddMonoid.End (Hat.Space (gaussian I u hu)))) (base : ∀ x, f x ∈ P)
    (inside : ∀ a k i j, entry I u hu (p a) k i j ∈ P)
    {L : Type} (b : L ↪ Branch) : ScalarAlgebraic.Supply f P L where
  base := base
  matrices x := units I u hu f (p (b x)) (hs (b x))
  inside := by
    intro x n h i j
    cases n with
    | zero => exact False.elim (Nat.lt_irrefl _ h)
    | succ k => exact inside (b x) k i j
  commute := by
    intro x y ne n h i j m g s t
    cases n with
    | zero => exact False.elim (Nat.lt_irrefl _ h)
    | succ k =>
      cases m with
      | zero => exact False.elim (Nat.lt_irrefl _ g)
      | succ l =>
        exact commute I u hu (p (b x)) (p (b y)) k l
          (.inl fun e => ne (b.injective (p.injective e))) i j s t

theorem extend (f : K →+* AddMonoid.End (Hat.Space (gaussian I u hu))) (p : Branch ↪ Branch) (hs : Ready I u hu f p)
    (P : Subring (AddMonoid.End (Hat.Space (gaussian I u hu)))) (base : ∀ x, f x ∈ P)
    (inside : ∀ a k i j, entry I u hu (p a) k i j ∈ P)
    (L : Type) [Field L] [Algebra K L] (hi : ∀ x : L, IsIntegral K x) :
    ∃ g : L →+* AddMonoid.End (Hat.Space (gaussian I u hu)), Function.Injective g ∧
      (∀ x, g (algebraMap K L x) = f x) ∧ (∀ x, g x ∈ P) := by
  obtain ⟨b⟩ := branches f hi
  letI := space_nontrivial (gaussian I u hu)
  obtain ⟨x,hx⟩ := exists_ne (0 : Hat.Space (gaussian I u hu))
  letI : Nontrivial (AddMonoid.End (Hat.Space (gaussian I u hu))) := ⟨1,0,fun e => hx (DFunLike.congr_fun e x)⟩
  exact ScalarAlgebraic.lift (supply I u hu f p hs P base inside b) hi

#print axioms Ready
#print axioms units
#print axioms supply
#print axioms extend

end Graviterra.MatrixSlots
