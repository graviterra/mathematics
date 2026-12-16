import TetraStereo.Combinatorics.ShortDescentProjection
import TetraStereo.Combinatorics.ShortDescentHeavy
import TetraStereo.Combinatorics.ShortDescentFrame

/-!
# Direct descent for configurations with three fixed coordinates

Only cross-ratios of forced directions at maximal silent supports
matter for this construction. All projections use the same two
coordinates and the same prime-linear functional.
-/
namespace Zakharov.Transport.Plane

open Finset EmptySimplexPacking
variable {ι K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    [DecidableEq ι] [Fintype ι] [Finite K]
    {B : ι → Fin 3 → ZMod p} {X : ι → Fin 2 → K}

def projected (B : ι → Fin 3 → ZMod p) (X : ι → Fin 2 → K)
    (U : Fin 2 → Fin 2 → K) (φ : K →ₗ[ZMod p] ZMod p) (i : ι) : Fin 5 → ZMod p :=
  Fin.append (B i) (fun j => φ (pair (U j) (X i)))

theorem descend (hp : 3 * 2 ^ Fintype.card ι < p)
    (h : Readout p (point B X)) {U : Fin 2 → Fin 2 → K} (ha : Aligned B X U) :
    ∃ φ : K →ₗ[ZMod p] ZMod p, Hollow p (projected B X U φ) := by
  classical
  choose a z w na det keep using guard h ha
  let s := univ.image a
  let D := univ.image (fun S => (z S,w S))
  have sa : s.card ≤ 2 ^ Fintype.card ι := card_image_le.trans (by simp)
  have da : D.card ≤ 2 ^ Fintype.card ι := card_image_le.trans (by simp)
  obtain ⟨φ,good,minor⟩ := avoid_minors (p:=p) s D (by omega)
    (by rintro _ hb; obtain ⟨S,_,rfl⟩ := mem_image.mp hb; exact na S)
    (by rintro _ hb; obtain ⟨S,_,rfl⟩ := mem_image.mp hb; exact det S)
  refine ⟨φ,fun f hz i j => ?_⟩
  by_contra ne
  let S := univ.image f
  have silent : Silent B f := by
    intro l
    simpa [projected,sum_apply] using congrFun hz (Fin.castAdd 2 l)
  apply keep S φ (good _ (mem_image_of_mem _ (mem_univ S)))
    (minor _ (mem_image_of_mem _ (mem_univ S))) f rfl silent ⟨i,j,ne⟩
  intro l
  rw [← pair_sum,map_sum]
  simpa [projected,sum_apply] using congrFun hz (Fin.natAdd 3 l)

def Compatible (B : ι → Fin 3 → ZMod p) (X : ι → Fin 2 → K) : Prop :=
  ∀ x y z u, Essential B X x → Essential B X y → Essential B X z → Essential B X u →
    wedge x z ≠ 0 → wedge u y ≠ 0 →
    ∃ r : ZMod p, wedge x u * wedge z y = algebraMap (ZMod p) K r * (wedge x z * wedge u y)

omit [Fintype ι] in
theorem Compatible.align (hc : Compatible B X) : ∃ U, Aligned B X U := by
  classical
  letI := Fintype.ofFinite K
  let D := univ.filter (Essential B X)
  have mem (u) : u ∈ D ↔ Essential B X u := by simp [D]
  obtain ⟨U,det,rep⟩ := invertible_of_ratios p D (by
    intro x hx y hy z hz u hu
    exact hc _ _ _ _ ((mem _).mp hx) ((mem _).mp hy) ((mem _).mp hz) ((mem _).mp hu))
  exact ⟨U,det,fun u he => rep u ((mem _).mpr he)⟩

theorem direct (hp : 3 * 2 ^ Fintype.card ι < p)
    (h : Readout p (point B X)) (hc : Compatible B X) :
    ∃ U : Fin 2 → Fin 2 → K, ∃ φ : K →ₗ[ZMod p] ZMod p,
      wedge (U 0) (U 1) ≠ 0 ∧ Hollow p (projected B X U φ) := by
  obtain ⟨U,ha⟩ := hc.align
  obtain ⟨φ,hφ⟩ := descend hp h ha
  exact ⟨U,φ,ha.1,hφ⟩

theorem global (hp : 3 * 2 ^ Fintype.card ι < p)
    (h : Readout p (point B X)) (hc : Compatible B X) :
    ∃ Y : ι → Fin 2 → K, Global p (point B Y) := by
  obtain ⟨U,φ,_,hh⟩ := direct hp h hc
  let Y (i : ι) (j : Fin 2) := algebraMap (ZMod p) K (φ (pair (U j) (X i)))
  have e : point B Y = fun i j => algebraMap (ZMod p) K (projected B X U φ i j) := by
    funext i j
    cases j using Fin.addCases (m:=3) (n:=2) with
    | left t => simp [point,projected]
    | right t => simp [point,projected,Y]
  exact ⟨Y,e.symm ▸ global_of_hollow K hh⟩

assert_kernel_only descend
assert_kernel_only Compatible.align
assert_kernel_only direct
assert_kernel_only global
#print axioms Zakharov.Transport.Plane.direct
#print axioms Zakharov.Transport.Plane.global
end Zakharov.Transport.Plane
