import TetraStereo.Combinatorics.ZakharovSixCritical
import TetraStereo.Combinatorics.ZakharovSixGluing

/-!
# Common directions and rational faces

Only the span over the coefficient field matters. Neither the scale of
the local readings nor their projected corrections need agree. A rational
face places no restriction on the direction.
-/

namespace Zakharov.Six
open Finset
variable {K : Type} [Field K] [CharZero K] {n h k : ℕ}
  {X : Fin n → Fin h → ℚ} {Y : Fin n → Fin (k+1) → K}

/-- f annihilates every relation invisible to the local rational readings. -/
def Allows (X : Fin n → Fin h → ℚ) (Y : Fin n → Fin k → K)
    (s : Finset (Fin n)) (f : Module.Dual K (Fin k → K)) : Prop :=
  ∀ e, OnBase X s e → ¬ Detects (OnBase X s) Y e → f (weight Y e) = 0

/-- Rational coordinates on projected relations, after an injective
change of height coordinates. The base need not span on this set. -/
def RationalFace (X : Fin n → Fin h → ℚ) (Y : Fin n → Fin k → K)
    (s : Finset (Fin n)) : Prop :=
  ∃ T : (Fin k → K) →ₗ[K] (Fin k → K), Function.Injective T ∧
    ∀ e, OnBase X s e → ∀ j, ∃ q : ℚ, T (weight Y e) j = (q : K)

theorem RationalFace.allows {s : Finset (Fin n)} (h : RationalFace X Y s)
    (f : Module.Dual K (Fin (k+1) → K)) : Allows X Y s f := by
  obtain ⟨T, inj, ht⟩ := h
  intro e he hn
  have hz : weight Y e = 0 := by
    apply inj
    rw [map_zero]
    ext j
    by_contra hne
    exact hn ⟨(LinearMap.proj j).comp T, fun d hd => ht d hd j, hne⟩
  rw [hz, map_zero]

theorem allows_scaled {s : Finset (Fin n)} {f : Module.Dual K (Fin (k+1) → K)}
    {a : K} (ha : a ≠ 0)
    (hr : ∀ e, OnBase X s e → ∃ q : ℚ, a * f (weight Y e) = (q : K)) :
    Allows X Y s f := by
  intro e he hn
  by_contra hne
  exact hn ⟨a • f, hr, mul_ne_zero ha hne⟩

theorem exchange_common (adm : Admissible X Y) {C : Finset (Fin n) → Prop}
    (cover : CoversSpan X Y C) {f : Module.Dual K (Fin (k+1) → K)}
    (hf : f ≠ 0) (allow : ∀ s, C s → Allows X Y s f) :
    ∃ (r : Fin n → ℚ) (U : Fin n → Fin k → K), Admissible (augmented X r) U := by
  let D (s) := C s ∧ HeightSpan X Y s
  have hd : CoversSpan X Y D := by
    intro s hs h
    obtain ⟨t,ht,le⟩ := cover s hs h
    exact ⟨t, ⟨ht, span_mono le h⟩, le⟩
  let F := (f.restrictScalars ℚ).comp (combine Y)
  have he (d) : F d = f (weight Y d) := by rw [weight_eq_sum]; rfl
  have le : silentSpan X Y D ≤ LinearMap.ker F := by
    apply Submodule.span_le.mpr
    rintro d ⟨s,hs,hbase,hno⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, he]
    exact allow s hs.1 d hbase hno
  apply exchange_of_span adm hd
  intro s hs
  by_contra! hall
  apply hf
  apply hs.2
  intro e hbase
  rw [← he]
  exact le (hall e hbase)

/-- Barycentric coordinates are integer-valued affine readings on X.
No point at the mean of a comparison needs to be occupied. -/
def GridReadings (X : Fin n → Fin h → ℚ) {d : ℕ} (p : Fin n → Fin d → ℕ) : Prop :=
  ∀ j, ∃ (c : ℚ) (L : Module.Dual ℚ (Fin h → ℚ)), ∀ i, (p i j : ℚ) = c + L (X i)

def face {d : ℕ} (p : Fin n → Fin d → ℕ) (j : Fin d) : Finset (Fin n) :=
  univ.filter fun i => p i j = 0

private theorem used_exists {ι : Type} {w : Comparison ι} {i : ι} (h : i ∈ used w) :
    ∃ j, w.left j = i := by
  classical
  obtain ⟨j,_,hj⟩ := mem_image.mp h
  exact ⟨j,hj⟩

theorem simplex_cover {d : ℕ} {p : Fin n → Fin (d+1) → ℕ}
    (grid : ∀ i, ∑ j, p i j = d) (hp : GridReadings X p)
    {s : Finset (Fin n)} (hs : Active X s) : ∃ j, s ⊆ face p j := by
  obtain ⟨w,rfl,hw⟩ := hs
  have pos : 0 < w.len := by obtain ⟨i,_⟩ := w.mixed; exact Nat.zero_lt_of_lt i.isLt
  have lt : ∃ j, ∑ a, p (w.left a) j < w.len := by
    by_contra! h
    have le := sum_le_sum (s := univ) (fun j _ => h j)
    rw [sum_comm (f := fun j a => p (w.left a) j)] at le
    simp only [grid, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at le
    rw [Nat.succ_mul, Nat.mul_comm d] at le
    omega
  obtain ⟨j,hj⟩ := lt
  obtain ⟨c,L,hL⟩ := hp j
  have hzero : ∑ i, delta w i * (p i j : ℚ) = 0 := by
    have hz := eval_affine (X := X) (Y := fun _ => (0 : Fin 0 → ℚ))
      (g := 0) (a := L) (c := c) (r := fun i => (p i j : ℚ))
      (fun i _ => by simp [hL]) (delta_base w X hw)
    simpa only [LinearMap.zero_apply, Rat.cast_id] using hz.symm
  rw [delta_sum, sub_eq_zero] at hzero
  have he : (∑ a, p (w.left a) j : ℕ) = 0 := by
    have hd : (w.len : ℤ) ∣ ((∑ a, p (w.left a) j : ℕ) : ℤ) := by
      refine ⟨∑ a, w.coeff a * (p (w.right a) j : ℤ), ?_⟩
      exact_mod_cast hzero
    by_contra hn
    have hd' : w.len ∣ ∑ a, p (w.left a) j := by exact_mod_cast hd
    exact hj.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd')
  refine ⟨j, fun i hi => mem_filter.mpr ⟨mem_univ i, ?_⟩⟩
  obtain ⟨a,rfl⟩ := used_exists hi
  exact Nat.eq_zero_of_le_zero ((single_le_sum (f := fun l => p (w.left l) j)
    (fun _ _ => Nat.zero_le _) (mem_univ a)).trans_eq he)

/-- One field direction suffices on every face of the integral simplex.
Faces with rational height coordinates impose no condition. -/
theorem simplex_exchange {d : ℕ} {p : Fin n → Fin (d+1) → ℕ}
    (grid : ∀ i, ∑ j, p i j = d) (hp : GridReadings X p)
    (adm : Admissible X Y) {f : Module.Dual K (Fin (k+1) → K)} (hf : f ≠ 0)
    (faces : ∀ j, RationalFace X Y (face p j) ∨
      ∃ a : K, a ≠ 0 ∧ ∀ e, OnBase X (face p j) e → ∃ q : ℚ, a * f (weight Y e) = (q : K)) :
    ∃ (r : Fin n → ℚ) (U : Fin n → Fin k → K), Admissible (augmented X r) U := by
  apply exchange_common adm (C := fun t => ∃ j, t = face p j) _ hf
  · rintro _ ⟨j,rfl⟩
    rcases faces j with h | ⟨a,ha,hr⟩
    · exact h.allows f
    · exact allows_scaled ha hr
  · intro s hs _
    obtain ⟨j,hj⟩ := simplex_cover grid hp hs
    exact ⟨_,⟨j,rfl⟩,hj⟩


/-- With two rational faces on the side-three tetrahedron, the other
two cannot share a primary direction at maximal rational rank three.
Each face gets its own independent nonzero scalar. -/
theorem Peak.no_coincident_tetra (peak : Peak K n 3 2)
    {A : Fin n → Fin 3 → ℚ} {B : Fin n → Fin 3 → K}
    (adm : Admissible A B) {p : Fin n → Fin 4 → ℕ}
    (grid : Gluing.OnGrid p) (hp : GridReadings A p)
    (c : RationalFace A B (face p 2)) (d : RationalFace A B (face p 3))
    (f : Module.Dual K (Fin 3 → K)) (hf : f ≠ 0)
    (a b : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (one : ∀ e, OnBase A (face p 0) e → ∃ q : ℚ, a * f (weight B e) = (q : K))
    (two : ∀ e, OnBase A (face p 1) e → ∃ q : ℚ, b * f (weight B e) = (q : K)) : False := by
  apply peak.higher
  have faces : ∀ j : Fin 4, RationalFace A B (face p j) ∨
      ∃ t : K, t ≠ 0 ∧ ∀ e, OnBase A (face p j) e → ∃ q : ℚ, t * f (weight B e) = (q : K) := by
    intro j
    fin_cases j
    · exact .inr ⟨a,ha,one⟩
    · exact .inr ⟨b,hb,two⟩
    · exact .inl c
    · exact .inl d
  obtain ⟨r,U,hU⟩ := simplex_exchange (d := 3) grid hp adm hf faces
  exact ⟨augmented A r,U,hU⟩

end Zakharov.Six
