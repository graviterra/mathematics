import TetraStereo.Gaussian.HatArithmeticRing
import TetraStereo.Gaussian.ScalarInvolutive

/-!
# Graviterra — setwise symmetry recovers the scalar fractions

Restrict to subrings of the operators that preserve every arithmetic
predicate by inclusion. If a subring has no nonzero square-zero element,
then normalization by every preserving involution already forces it to be
central. In particular every normalized division ring is commutative and
fixed pointwise. Conjugation by an arbitrary symmetry is written using its
forward and inverse operators.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Invisible

open Filter ScalarTerms Reconstruction Normalizer

theorem full (S : System) : InAmbient (ambient S) (table S) := by
  intro I _ P hp
  exact hp

variable {S : System} [Module ℚ (Space S)] {A : Subring (End S)}

abbrev allOperators (S : System) [Module ℚ (Space S)] := endRing (full S)

def Normal (A : Subring (End S)) : Prop :=
  ∀ g ∈ allOperators S, ∀ h ∈ allOperators S, g*h = 1 → h*g = 1 → ∀ x ∈ A, g*x*h ∈ A

def Pointwise (A : Subring (End S)) : Prop :=
  ∀ g ∈ allOperators S, ∀ h ∈ allOperators S, g*h = 1 → h*g = 1 → ∀ x ∈ A, g*x*h = x

theorem Pointwise.normal (h : Pointwise A) : Normal A := by
  intro g hg f hf e e' x hx
  rwa [h g hg f hf e e' x hx]

theorem Normal.stable (h : Normal A) : Stable (allOperators S) A :=
  fun g hg e => h g hg g hg e e

theorem central_pointwise (h : A ≤ core (preservers S)) : Pointwise A := by
  intro g hg f _ e _ x hx
  have hc : g * x = x * g := (core_mem.mp (h hx)).1 g hg
  rw [hc,mul_assoc,e,mul_one]

theorem stable_central (ha : A ≤ allOperators S) (hr : Reduced A)
    (h : Stable (allOperators S) A) : A ≤ core (preservers S) := by
  intro x hx
  have hc := (normalized (full S) hr).mp h x hx
  rw [core_mem]
  refine ⟨fun g hg => LinearMap.ext (hc g hg),?_⟩
  exact fun g hg => (hg x (ha hx)).symm

theorem equivalences (ha : A ≤ allOperators S) (hr : Reduced A) :
    (Normal A ↔ A ≤ core (preservers S)) ∧
    (Stable (allOperators S) A ↔ A ≤ core (preservers S)) ∧
    (Pointwise A ↔ A ≤ core (preservers S)) :=
  ⟨⟨fun h => stable_central ha hr h.stable,fun h => (central_pointwise h).normal⟩,
   ⟨stable_central ha hr,fun h => (central_pointwise h).normal.stable⟩,
   ⟨fun h => stable_central ha hr h.normal.stable,central_pointwise⟩⟩

variable {N : ℕ → ℕ} (d : Dyadic S N) (hn : Tendsto N (along S) atTop)

include d hn in
theorem normal_iff (ha : A ≤ allOperators S) (hr : Reduced A) :
    Normal A ↔ ∀ x ∈ A, Fraction N x := by
  rw [(equivalences ha hr).1]
  exact ⟨fun h x hx => (mem_center d hn x).mp (h hx),
    fun h x hx => (mem_center d hn x).mpr (h x hx)⟩

variable {K : Type} [DivisionRing K] (f : K →+* End S)

theorem reduced_range : Reduced f.range := by
  rintro _ ⟨x,rfl⟩ hx
  letI := space_nontrivial S
  have hz : x*x = 0 := f.injective (by rw [map_mul,hx,map_zero])
  rw [mul_self_eq_zero.mp hz,map_zero]

theorem abelian (ha : f.range ≤ allOperators S) (h : Stable (allOperators S) f.range) :
    ∀ x y : K, x*y = y*x := by
  letI := space_nontrivial S
  have hc := stable_central ha (reduced_range f) h
  intro x y
  apply f.injective
  rw [map_mul,map_mul]
  exact (core_mem.mp (hc ⟨y,rfl⟩)).2 _ (core_mem.mp (hc ⟨x,rfl⟩)).1

include d hn in
theorem division (ha : f.range ≤ allOperators S) :
    Normal f.range ↔ ∀ x : K, Fraction N (f x) := by
  rw [normal_iff d hn ha (reduced_range f)]
  exact ⟨fun h x => h _ ⟨x,rfl⟩,by rintro h _ ⟨x,rfl⟩; exact h x⟩

theorem gaussian_division (I : Type) [Fintype I] [Nonempty I]
    (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    let G := Shear.gaussian I u hu
    letI := rational G (regular_int G (Shear.stageShear I u hu) (Shear.regular I u hu))
    ∀ f : K →+* End G, f.range ≤ allOperators G →
      ((Normal f.range ↔ ∀ x : K, Fraction Shear.depth (f x)) ∧
       (Stable (allOperators G) f.range → (∀ x y : K, x*y = y*x) ∧ Pointwise f.range)) := by
  let G := Shear.gaussian I u hu
  letI := rational G (regular_int G (Shear.stageShear I u hu) (Shear.regular I u hu))
  exact fun f ha => ⟨division (gaussian_dyadic I u hu) (depth_diverges I u hu) f ha,
    fun h => ⟨abelian f ha h,central_pointwise (stable_central ha (reduced_range f) h)⟩⟩

#print axioms equivalences
#print axioms normal_iff
#print axioms abelian
#print axioms division
#print axioms gaussian_division

end Graviterra.Hat.Arithmetic.Invisible
