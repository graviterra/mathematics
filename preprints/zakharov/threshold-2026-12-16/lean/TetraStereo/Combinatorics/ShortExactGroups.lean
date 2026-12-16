import TetraStereo.Combinatorics.ShortExactGroupsSites

/-!
# Four distinct forced directions on positive-dimensional groups

The cover may enlarge maximal active supports. A direction valid on the
whole group restricts to its apex, where forcedness fixes the direction
up to a scalar. Rescaling all four witnesses preserves the cross-ratio.
-/
namespace Zakharov.Transport.Plane
open Finset

variable {ι K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    {B : ι → Fin 3 → ZMod p} {X : ι → Fin 2 → K} {S T : Finset ι}

omit [Algebra (ZMod p) K] in
private theorem proportional {u v : Fin 2 → K} (nu : u ≠ 0) (nv : v ≠ 0)
    (e : wedge u v = 0) : ∃ a : K, a ≠ 0 ∧ v = a • u := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp nu
  change u j ≠ 0 at hj
  have h : v = (v j / u j) • u := by
    funext i
    rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hj]
    unfold wedge at e
    fin_cases i <;> fin_cases j
    · rfl
    · change v 0 * u 1 = v 1 * u 0
      linear_combination -e
    · change v 1 * u 0 = v 0 * u 1
      linear_combination e
    · rfl
  exact ⟨_,fun hz => nv (h.trans (by rw [hz,zero_smul])),h⟩

/-- A direction appearing on any covering group is parallel to the
one forced below it, and is itself forced at both levels. -/
theorem Forced.lift {u v : Fin 2 → K} (h : Forced B X S u) (nu : u ≠ 0)
    (sub : S ⊆ T) (hv : On B X T v) (nv : v ≠ 0) :
    Forced B X S v ∧ Forced B X T v ∧ ∃ a : K, a ≠ 0 ∧ v = a • u := by
  have e := h.2 v (hv.restrict sub)
  have down : Forced B X S v :=
    ⟨hv.restrict sub,fun w hw => wedge_zero_of_common nu e (h.2 w hw)⟩
  exact ⟨down,⟨hv,fun w hw => down.2 w (hw.restrict sub)⟩,proportional nu nv e⟩

omit [Algebra (ZMod p) K] in
private theorem wedge_scale (u v : Fin 2 → K) (a b : K) :
    wedge (a • u) (b • v) = a * b * wedge u v := by
  simp only [wedge,Pi.smul_apply,smul_eq_mul]
  ring

omit [Algebra (ZMod p) K] in
private theorem wedge_flip {u v : Fin 2 → K} (h : wedge u v ≠ 0) : wedge v u ≠ 0 := by
  intro e
  apply h
  unfold wedge at *
  linear_combination -e

private theorem bad_rescale {x y z u : Fin 2 → K} {a b c d : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (h : ¬∃ r : ZMod p, wedge x u * wedge z y =
      algebraMap (ZMod p) K r * (wedge x z * wedge u y)) :
    ¬∃ r : ZMod p, wedge (a • x) (d • u) * wedge (c • z) (b • y) =
      algebraMap (ZMod p) K r * (wedge (a • x) (c • z) * wedge (d • u) (b • y)) := by
  rintro ⟨r,hr⟩
  apply h
  refine ⟨r,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ha hb) (mul_ne_zero hc hd))
  simp only [wedge_scale] at hr
  linear_combination hr

variable [DecidableEq ι]

private theorem Obstruction.family (h : Obstruction B X) :
    ∃ u : Fin 4 → Fin 2 → K, (∀ i, Essential B X (u i)) ∧
      (∀ i j, i ≠ j → wedge (u i) (u j) ≠ 0) ∧
      (¬∃ r : ZMod p, wedge (u 0) (u 3) * wedge (u 2) (u 1) =
        algebraMap (ZMod p) K r * (wedge (u 0) (u 2) * wedge (u 3) (u 1))) := by
  obtain ⟨x,y,z,u,ex,ey,ez,eu,xy,xz,xu,zy,uy,zu,bad⟩ := h
  refine ⟨![x,y,z,u],?_,?_,bad⟩
  · intro i
    fin_cases i <;> assumption
  · intro i j ne
    fin_cases i <;> fin_cases j <;>
      first | exact (ne rfl).elim | assumption | apply wedge_flip; assumption

variable {m : ℕ} {B : Fin m → Fin 3 → ZMod p} {X : Fin m → Fin 2 → K}

/-- At a size above the weak maximum every saturated cover has a quartet
of positive-dimensional groups. Each carries a nonzero forced direction,
witnessed already on an inclusion-maximal active support in that group. -/
theorem groups_above [Finite K] (hp : 3 * 2 ^ m < p) (h : Readout p (point B X))
    (gap : weak p 5 < m) (cap : ∀ b, (univ.filter fun i => B i = b).card ≤ weak p 2)
    (G : Finset (Fin m) → Prop) (cover : CoversSpread B G) (closed : Saturated B G)
    (onG : ∀ T, G T → ∃ v, v ≠ 0 ∧ On B X T v) :
    ∃ T : Fin 4 → Finset (Fin m), ∃ v : Fin 4 → Fin 2 → K,
      (∀ i, G (T i) ∧ Spread B (T i) ∧ v i ≠ 0 ∧ Forced B X (T i) (v i) ∧
        ∃ S, S ⊆ T i ∧ Apex B S ∧ Forced B X S (v i)) ∧
      (∀ i j, i ≠ j → wedge (v i) (v j) ≠ 0) ∧
      (∀ i j, i ≠ j → ¬ T i ⊆ T j) ∧
      (¬∃ r : ZMod p, wedge (v 0) (v 3) * wedge (v 2) (v 1) =
        algebraMap (ZMod p) K r * (wedge (v 0) (v 2) * wedge (v 3) (v 1))) := by
  obtain ⟨Y,hy,_,locate⟩ := replace_sites h cap G cover closed
  obtain ⟨u,hu,ne,bad⟩ := (above_weak hp hy gap).family
  choose S T hs using fun i => locate _ (hu i)
  choose v hv using fun i => onG _ (hs i).2.2.1
  have lift (i) := (hs i).2.1.lift (hu i).1 (hs i).2.2.2.2 (hv i).2 (hv i).1
  choose a ha using fun i => (lift i).2.2
  have independent (i j : Fin 4) (hij : i ≠ j) : wedge (v i) (v j) ≠ 0 := by
    rw [(ha i).2,(ha j).2,wedge_scale]
    exact mul_ne_zero (mul_ne_zero (ha i).1 (ha j).1) (ne i j hij)
  refine ⟨T,v,fun i => ?_,independent,fun i j hij => ?_,?_⟩
  · obtain ⟨ap,_,gt,sp,sub⟩ := hs i
    exact ⟨gt,sp,(hv i).1,(lift i).2.1,S i,sub,ap,(lift i).1⟩
  · exact ((lift i).2.1.incomparable (lift j).2.1 (independent i j hij)).1
  · rw [(ha 0).2,(ha 1).2,(ha 2).2,(ha 3).2]
    exact bad_rescale (ha 0).1 (ha 1).1 (ha 2).1 (ha 3).1 bad

assert_kernel_only Forced.lift
assert_kernel_only groups_above
#print axioms Zakharov.Transport.Plane.groups_above
end Zakharov.Transport.Plane
