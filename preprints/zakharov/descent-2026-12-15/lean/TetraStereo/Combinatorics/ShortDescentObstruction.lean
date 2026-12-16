import TetraStereo.Combinatorics.ShortDescentDirect

/-!
# Four forced supports in every failed two-coordinate descent

The ratio depends only on the four directions. Its denominator is
nonzero. All six pairs of supports are incomparable, even if their
lists were chosen with repetitions.
-/
namespace Zakharov.Transport.Plane
open Finset

variable {ι K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    [DecidableEq ι] {B : ι → Fin 3 → ZMod p} {X : ι → Fin 2 → K}

def Obstruction (B : ι → Fin 3 → ZMod p) (X : ι → Fin 2 → K) : Prop :=
  ∃ x y z u, Essential B X x ∧ Essential B X y ∧ Essential B X z ∧ Essential B X u ∧
    wedge x y ≠ 0 ∧ wedge x z ≠ 0 ∧ wedge x u ≠ 0 ∧
    wedge z y ≠ 0 ∧ wedge u y ≠ 0 ∧ wedge z u ≠ 0 ∧
    (¬∃ r : ZMod p, wedge x u * wedge z y = algebraMap (ZMod p) K r * (wedge x z * wedge u y))

theorem incompatible : ¬ Compatible B X ↔ Obstruction B X := by
  constructor
  · intro h
    unfold Compatible at h
    push Not at h
    obtain ⟨x,y,z,u,ex,ey,ez,eu,xz,uy,ne⟩ := h
    have bad := not_exists.mpr ne
    obtain ⟨xy,xu,zy,zu⟩ := distinct_of_bad_ratio p xz uy bad
    exact ⟨x,y,z,u,ex,ey,ez,eu,xy,xz,xu,zy,uy,zu,bad⟩
  · rintro ⟨x,y,z,u,ex,ey,ez,eu,_,xz,_,_,uy,_,bad⟩ hc
    exact bad (hc x y z u ex ey ez eu xz uy)

theorem Obstruction.four (h : Obstruction B X) :
    ∃ S : Fin 4 → Finset ι, (∀ i, Apex B (S i)) ∧
      (∀ i j, i ≠ j → ¬ S i ⊆ S j) ∧
      ∀ i, ∃ u, u ≠ 0 ∧ Forced B X (S i) u := by
  obtain ⟨x,y,z,u,⟨nx,A,ha,fa⟩,⟨ny,C,hc,fc⟩,⟨nz,D,hd,fd⟩,⟨nu,E,he,fe⟩,
    xy,xz,xu,zy,uy,zu,_⟩ := h
  have ac := fa.incomparable fc xy
  have ad := fa.incomparable fd xz
  have ae := fa.incomparable fe xu
  have dc := fd.incomparable fc zy
  have ec := fe.incomparable fc uy
  have de := fd.incomparable fe zu
  refine ⟨![A,C,D,E],?_,?_,?_⟩
  · intro i
    fin_cases i <;> assumption
  · intro i j ne
    fin_cases i <;> fin_cases j <;>
      first | exact (ne rfl).elim | exact ac.1 | exact ac.2 | exact ad.1 | exact ad.2
            | exact ae.1 | exact ae.2 | exact dc.1 | exact dc.2 | exact ec.1 | exact ec.2
            | exact de.1 | exact de.2
  · intro i
    fin_cases i
    · exact ⟨x,nx,fa⟩
    · exact ⟨y,ny,fc⟩
    · exact ⟨z,nz,fd⟩
    · exact ⟨u,nu,fe⟩

variable [Finite K]

theorem obstruction [Fintype ι] (hp : 3 * 2 ^ Fintype.card ι < p)
    (h : Readout p (point B X))
    (fail : ¬ ∃ Y : ι → Fin 2 → K, Global p (point B Y)) :
    Obstruction B X :=
  incompatible.mp (fun hc => fail (global hp h hc))

theorem above_weak {m : ℕ} {B : Fin m → Fin 3 → ZMod p} {X : Fin m → Fin 2 → K}
    (hp : 3 * 2 ^ m < p) (h : Readout p (point B X)) (gap : weak p 5 < m) :
    Obstruction B X := by
  apply obstruction (by simpa) h
  rintro ⟨Y,hy⟩
  exact gap.not_ge ((global_max K).mp ⟨_,hy⟩)

assert_kernel_only incompatible
assert_kernel_only Obstruction.four
assert_kernel_only obstruction
assert_kernel_only above_weak
#print axioms Zakharov.Transport.Plane.above_weak
end Zakharov.Transport.Plane
