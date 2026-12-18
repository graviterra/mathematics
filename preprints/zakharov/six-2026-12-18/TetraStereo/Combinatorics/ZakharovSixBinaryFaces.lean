import TetraStereo.Combinatorics.ZakharovSixEscape
import TetraStereo.Combinatorics.ZakharovSixPolynomial
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Binary readings on the four faces of an integral tetrahedron

Given rationality of the eight levels, `exchange` produces one more rational
coordinate. When the tests separate heights, or have at most three directions,
`rationalize` gives three rational heights by specializing finitely many
determinants simultaneously.

The level count and the cube obstruction are separate. The endpoint
`excluded_of_census` lists the local numerical and geometric inputs from
`docs/papers/zakharov-descent/tetrahedron-binary.md` still needed to derive
level rationality. In particular it does not certify the table enumeration.
-/

noncomputable section
namespace Zakharov.Six.BinaryFaces
open Finset

variable {K : Type} [Field K] [CharZero K] {n h : ℕ}
  {X : Fin n → Fin h → ℚ} {Y : Fin n → Fin 3 → K}
  {p : Fin n → Fin 4 → ℕ} {r : Fin 4 → Fin n → Fin 2}
  {b : Fin 4 → Module.Dual K (Fin 3 → K)}

/-- The two binary levels on the corresponding tetrahedral face. -/
def level (p : Fin n → Fin 4 → ℕ) (r : Fin 4 → Fin n → Fin 2)
    (i : Fin 4) (j : Fin 2) := (face p i).filter fun a => r i a = j

/-- Values of a reading off its face may be chosen arbitrarily. -/
def Readings (X : Fin n → Fin h → ℚ) (Y : Fin n → Fin 3 → K)
    (p : Fin n → Fin 4 → ℕ) (r : Fin 4 → Fin n → Fin 2)
    (b : Fin 4 → Module.Dual K (Fin 3 → K)) : Prop :=
  ∀ i, ∃ (c : K) (a : (Fin h → ℚ) →ₗ[ℚ] K),
    ∀ x ∈ face p i, ((r i x).val : K) = c + a (X x) + b i (Y x)

theorem Readings.eval (hr : Readings X Y p r b)
    (i : Fin 4) {e : Fin n → ℚ} (he : OnBase X (face p i) e) :
    b i (weight Y e) = ((∑ x, e x * ((r i x).val : ℚ) : ℚ) : K) := by
  obtain ⟨c,a,ha⟩ := hr i
  exact eval_affine (r := fun x => ((r i x).val : ℚ)) (c := c) (a := a)
    (fun x hx => by simpa using ha x hx) he

/-- A mixed comparison with integral binary mean is supported on one level. -/
theorem binary_on_parent {w : Comparison (Fin n)} {S : Finset (Fin n)} {t : Fin n → Fin 2}
    (hs : used w ⊆ S) (hz : ∑ x, delta w x * ((t x).val : ℚ) = 0) :
    ∃ j, used w ⊆ S.filter fun a => t a = j := by
  let B (x : Fin n) (_ : Fin 1) : ℚ := (t x).val
  let v (x : Fin n) (a : Fin 2) := if a = 0 then (t x).val else 1 - (t x).val
  have hv : ∀ x, ∑ a, v x a = 1 := by
    intro x
    simp [Fin.sum_univ_two,v]
    omega
  have hg : GridReadings B v := by
    intro a
    by_cases h0 : a = 0
    · exact ⟨0,LinearMap.proj 0, fun x => by simp [B,v,h0]⟩
    · refine ⟨1,-LinearMap.proj 0, fun x => ?_⟩
      have le : (t x).val ≤ 1 := by omega
      simp [B,v,h0,Nat.cast_sub le, sub_eq_add_neg]
  have hw : weight B (delta w) = 0 := by
    ext a
    simpa [weight,B] using hz
  obtain ⟨j,hj⟩ := simplex_cover (d := 1) hv hg ⟨w,rfl,hw⟩
  refine ⟨j, fun x hx => mem_filter.mpr ⟨hs hx, ?_⟩⟩
  have h := (mem_filter.mp (hj hx)).2
  dsimp [v] at h
  split at h <;> omega

theorem binary_level {w : Comparison (Fin n)} {i : Fin 4}
    (hs : used w ⊆ face p i)
    (hz : ∑ x, delta w x * ((r i x).val : ℚ) = 0) :
    ∃ j, used w ⊆ level p r i j :=
  binary_on_parent (t := r i) hs hz

/-- When the four covectors have a common null vector, perform one
exchange preserving the first reading on every face. -/
theorem common_exchange (grid : ∀ x, ∑ i, p x i = 3) (hp : GridReadings X p)
    (adm : Admissible X Y) (hr : Readings X Y p r b)
    (rat : ∀ i j, RationalFace X Y (level p r i j))
    {v : Fin 3 → K} (hv : v ≠ 0) (hb : ∀ i, b i v = 0) :
    ∃ (a : Fin n → ℚ) (Z : Fin n → Fin 2 → K), Admissible (augmented X a) Z := by
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  apply exchange_after_test adm (f := LinearMap.proj j) (v := v) hj
  intro w hw
  obtain ⟨i,hs⟩ := simplex_cover (d := 3) grid hp ⟨w,rfl,hw⟩
  refine ⟨b i, hb i, fun e he => ⟨_, hr.eval i (he.mono hs)⟩, ?_⟩
  intro h
  rw [hr.eval i ((delta_base w X hw).mono hs), Rat.cast_eq_zero] at h
  obtain ⟨c,hc⟩ := binary_level (r := r) hs h
  exact ((rat i c).allows _).mono hc

/-- An invertible choice of three height rows in which all four
scaled tests remain visible after any additive specialization. -/
def Framed (b : Fin 4 → Module.Dual K (Fin 3 → K)) : Prop :=
  ∃ (T : (Fin 3 → K) →ₗ[K] (Fin 3 → K)) (u : Fin 4 → K),
    Function.Injective T ∧ (∀ i, u i ≠ 0) ∧
    ∀ (f : K →ₗ[ℚ] ℚ) (y : Fin 3 → K), (∀ j, f (T y j) = 0) →
      ∀ i, f (u i * b i y) = 0

/-- One dependence among four tests suffices. The nonzero coefficients
rescale their tests. The zero coefficients leave the other tests intact. -/
theorem frame_of_separating (sep : ∀ v, (∀ i, b i v = 0) → v = 0) :
    Framed b := by
  classical
  have h : ¬ LinearIndependent K b := by
    intro li
    have le := li.fintype_card_le_finrank
    rw [Subspace.dual_finrank_eq, Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at le
    omega
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨c,hc,j,hj⟩ := h
  let u (i : Fin 4) := if c i = 0 then 1 else c i
  have hu (i) : u i ≠ 0 := by
    unfold u
    split <;> simp [*]
  let T := LinearMap.pi (fun l : Fin 3 => u (j.succAbove l) • b (j.succAbove l))
  have recover {A : Type} [AddCommGroup A] (f : K →+ A) (y : Fin 3 → K)
      (hz : ∀ l, f (T y l) = 0) : ∀ i, f (u i * b i y) = 0 := by
    have he (i : Fin 4) (hi : i ≠ j) : f (u i * b i y) = 0 := by
      obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hi
      exact hz l
    intro i
    by_cases hi : i = j
    · subst i
      have hsum := congrArg f (LinearMap.congr_fun hc y)
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.zero_apply, map_sum, map_zero] at hsum
      rw [sum_eq_single j] at hsum
      · simpa [u,hj] using hsum
      · intro i _ hij
        by_cases hi : c i = 0
        · simp [hi]
        · simpa [u,hi] using he i hij
      · simp
    exact he i hi
  refine ⟨T,u,LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_),hu,
    fun f y => recover f.toAddMonoidHom y⟩
  intro y hy
  apply sep y
  intro i
  exact (mul_eq_zero.mp (recover (AddMonoidHom.id K) y (fun l => congrFun hy l) i)).resolve_left
    (hu i)

open MvPolynomial in
/-- Preserve a finite family of invertible height matrices and nonzero
scales under a single rational linear map of the coefficient field. -/
theorem specialize {S : Type} [Fintype S] (M : S → Matrix (Fin 3) (Fin 3) K)
    (hM : ∀ s, Function.Injective (M s).mulVec) (u : Fin 4 → K) (hu : ∀ i, u i ≠ 0) :
    ∃ f : K →ₗ[ℚ] ℚ, (∀ i, f (u i) ≠ 0) ∧
      ∀ s, Function.Injective ((M s).map f).mulVec := by
  have hd (s) : (M s).det ≠ 0 := by
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.mulVec_injective_iff_isUnit.mp (hM s))).ne_zero
  let P : MvPolynomial K ℚ :=
    (∏ i, MvPolynomial.X (u i)) * ∏ s, ((M s).map MvPolynomial.X).det
  have hP : aeval (id : K → K) P ≠ 0 := by
    have ev (s) :
        aeval (id : K → K) (((M s).map MvPolynomial.X).det : MvPolynomial K ℚ) = (M s).det := by
      simp only [Matrix.det_fin_three, Matrix.map_apply, map_sub, map_mul, map_add, aeval_X, id_eq]
    simp only [P, map_mul, map_prod, aeval_X, id_eq, ev]
    exact mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => hu i)
      (prod_ne_zero_iff.mpr fun s _ => hd s)
  obtain ⟨f,_,hf⟩ := avoidPolynomial P hP
  have ev (s) : eval f (((M s).map MvPolynomial.X).det : MvPolynomial K ℚ) =
      ((M s).map f).det := by
    simp only [Matrix.det_fin_three, Matrix.map_apply, map_sub, map_mul, map_add, eval_X]
  simp only [P, map_mul, map_prod, eval_X, ev, ne_eq, mul_eq_zero,
    not_or, prod_eq_zero_iff, mem_univ, true_and, not_exists] at hf
  exact ⟨f,hf.1,fun s => Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hf.2 s)))⟩

/-- On each rational subset the change to the global frame is a
nonsingular matrix applied to rational columns. Its specialized determinant
protects every comparison at once, regardless of its length. -/
theorem preserve {S : Type} [Fintype S] {s : S → Finset (Fin n)}
    (rat : ∀ z, RationalFace X Y (s z))
    {T : (Fin 3 → K) →ₗ[K] (Fin 3 → K)} (hT : Function.Injective T)
    {u : Fin 4 → K} (hu : ∀ i, u i ≠ 0) :
    ∃ f : K →ₗ[ℚ] ℚ, (∀ i, f (u i) ≠ 0) ∧
      ∀ z e, OnBase X (s z) e → (∀ j, f (T (weight Y e) j) = 0) → weight Y e = 0 := by
  choose R hinj rational using rat
  let E (z) := LinearEquiv.ofInjectiveEndo (R z) (hinj z)
  let M (z) := LinearMap.toMatrix' (T.comp (E z).symm.toLinearMap)
  have hM (z) : Function.Injective (M z).mulVec := by
    intro v w hv
    simp only [M,LinearMap.toMatrix'_mulVec,LinearMap.comp_apply,LinearEquiv.coe_coe] at hv
    exact (E z).symm.injective (hT hv)
  obtain ⟨f,hf,hm⟩ := specialize M hM u hu
  refine ⟨f,hf,?_⟩
  intro z e he hz
  choose q hq using rational z e he
  have hr : (fun j => (q j : K)) = E z (weight Y e) := (funext hq).symm
  have hy : (M z).mulVec (fun j => (q j : K)) = T (weight Y e) := by
    simp [hr,M]
  have hq0 : q = 0 := by
    apply hm z
    rw [Matrix.mulVec_zero]
    ext j
    have h := hz j
    rw [← hy] at h
    simp only [Matrix.mulVec,dotProduct, map_sum] at h
    have hh (x : K) (a : ℚ) : f (x * a) = f x * a := by
      rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
    simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, hh, Pi.zero_apply] using h
  apply (E z).injective
  rw [← hr,hq0,map_zero]
  ext j
  simp

/-- All comparisons survive simultaneously. No hypotheses on how adjacent
readings agree on their shared edge are required. -/
theorem rationalize (grid : ∀ x, ∑ i, p x i = 3) (hp : GridReadings X p)
    (adm : Admissible X Y) (hr : Readings X Y p r b)
    (rat : ∀ i j, RationalFace X Y (level p r i j))
    (frm : Framed b) :
    ∃ Z : Fin n → Fin 3 → ℚ, ∀ w, weight X (delta w) = 0 → weight Z (delta w) ≠ 0 := by
  obtain ⟨T,u,hT,hu,recover⟩ := frm
  obtain ⟨f,hf,hs⟩ := preserve (S := Fin 4 × Fin 2) (s := fun z => level p r z.1 z.2)
    (X := X) (Y := Y) (fun z => rat z.1 z.2) hT hu
  refine ⟨project f (T ∘ Y), ?_⟩
  intro w hw hz
  have hz' (j) : f (T (weight Y (delta w)) j) = 0 := by
    rw [← weight_linear, project_weight, hz, Pi.zero_apply]
  obtain ⟨i,hi⟩ := simplex_cover (d := 3) grid hp ⟨w,rfl,hw⟩
  have hd := delta_base w X hw
  have hh := recover f (weight Y (delta w)) hz' i
  rw [hr.eval i (hd.mono hi), mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul] at hh
  obtain ⟨j,hj⟩ := binary_level (r := r) hi ((mul_eq_zero.mp hh).resolve_right (hf i))
  obtain ⟨g,_,hg⟩ := adm.localTest w hw
  exact hg (by rw [hs (i,j) _ (hd.mono hj) hz',map_zero])

/-- Either the primary tests have a common null vector, or the determinant
specialization gives three rational heights, one of which we promote. -/
theorem exchange (grid : ∀ x, ∑ i, p x i = 3) (hp : GridReadings X p)
    (adm : Admissible X Y) (hr : Readings X Y p r b)
    (rat : ∀ i j, RationalFace X Y (level p r i j)) :
    ∃ (a : Fin n → ℚ) (Z : Fin n → Fin 2 → K), Admissible (augmented X a) Z := by
  by_cases sep : ∀ v, (∀ i, b i v = 0) → v = 0
  · obtain ⟨Z,hZ⟩ := rationalize grid hp adm hr rat (frame_of_separating sep)
    let W (x : Fin n) (j : Fin 3) : K := Z x j
    have ha : Admissible X W := by
      apply Local.admissible
      intro w hw
      obtain ⟨j,hj⟩ : ∃ j, weight Z (delta w) j ≠ 0 := by
        by_contra! h
        exact hZ w hw (funext h)
      have hc (e) : (LinearMap.proj j : Module.Dual K (Fin 3 → K)) (weight W e) = ((weight Z e j : ℚ) : K) := by
        simp [W,weight,Rat.smul_def]
      refine ⟨LinearMap.proj j, fun e _ => ⟨_,hc e⟩, ?_⟩
      rw [hc,Rat.cast_ne_zero]
      exact hj
    have hn : (LinearMap.proj 0 : Module.Dual K (Fin 3 → K)) ≠ 0 := by
      intro h
      have he := LinearMap.congr_fun h (fun _ => 1)
      simp at he
    exact ⟨fun x => Z x 0,promote_affine ha (c := 0) (a := 0) hn
      (fun x => by simp [W])⟩
  push Not at sep
  obtain ⟨v,hb,hv⟩ := sep
  exact common_exchange grid hp adm hr rat hv hb

theorem excluded {X : Fin n → Fin 3 → ℚ} (peak : Peak K n 3 2)
    (grid : ∀ x, ∑ i, p x i = 3) (hp : GridReadings X p)
    (adm : Admissible X Y) (hr : Readings X Y p r b)
    (rat : ∀ i j, RationalFace X Y (level p r i j)) : False := by
  obtain ⟨_,_,ha⟩ := exchange grid hp adm hr rat
  exact peak.higher ⟨_,_,ha⟩

/-- Any family taking nonzero scalar multiples from a normalized family
inherits its rational specialization property. -/
theorem Framed.rescale {d : Fin 4 → Module.Dual K (Fin 3 → K)} (hd : Framed d)
    (cover : ∀ i, ∃ j, ∃ a : K, a ≠ 0 ∧ b i = a • d j) : Framed b := by
  choose j a ha hb using cover
  obtain ⟨T,u,hT,hu,h⟩ := hd
  refine ⟨T,fun i => u (j i) / a i,hT,fun i => div_ne_zero (hu _) (ha i),?_⟩
  intro f y hy i
  rw [hb i,LinearMap.smul_apply,smul_eq_mul,← mul_assoc,div_mul_cancel₀ _ (ha i)]
  exact h f y hy (j i)

/-- Three directions always admit a rational frame. A kernel of
dimension at most one needs at most one extra coordinate. Otherwise
all the original tests already have the same direction. -/
theorem frame_of_three (hn : ∀ i, b i ≠ 0) (d : Fin 3 → Module.Dual K (Fin 3 → K))
    (cover : ∀ i, ∃ j, ∃ a : K, a ≠ 0 ∧ b i = a • d j) : Framed b := by
  let D := LinearMap.pi d
  by_cases hk : Module.finrank K (LinearMap.ker D) ≤ 1
  · obtain ⟨z,hz⟩ := finrank_le_one_iff.mp hk
    obtain ⟨l,hl⟩ : ∃ l, z.val l = 0 → z.val = 0 := by
      by_contra! h
      exact (h 0).2 (funext fun j => (h j).1)
    let B : Fin 4 → Module.Dual K (Fin 3 → K) := Fin.cons (LinearMap.proj l) d
    have frm : Framed B := by
      apply frame_of_separating
      intro v hv
      have he : D v = 0 := funext fun j => by simpa [B,D] using hv j.succ
      obtain ⟨a,ha⟩ := hz ⟨v,LinearMap.mem_ker.mpr he⟩
      have h : a • z.val = v := congrArg Subtype.val ha
      have hh : v l = 0 := by simpa [B] using hv 0
      rw [← h, Pi.smul_apply, smul_eq_mul] at hh
      rw [← h]
      rcases mul_eq_zero.mp hh with ha | h0
      · rw [ha,zero_smul]
      · rw [hl h0,smul_zero]
    apply frm.rescale
    intro i
    obtain ⟨j,a,ha,h⟩ := cover i
    exact ⟨j.succ,a,ha,by simpa [B] using h⟩
  have hr : Module.finrank K (LinearMap.range D) ≤ 1 := by
    have eq := D.finrank_range_add_finrank_ker
    rw [Module.finrank_pi, Fintype.card_fin] at eq
    omega
  obtain ⟨z,hz⟩ := finrank_le_one_iff.mp hr
  choose j a _ hb using cover
  let w (i : Fin 4) := a i * z.val (j i)
  have hw (v) : ∃ c : K, ∀ i, b i v = c * w i := by
    obtain ⟨c,hc⟩ := hz ⟨D v,LinearMap.mem_range_self D v⟩
    have e : D v = c • z.val := (congrArg Subtype.val hc).symm
    refine ⟨c,fun i => ?_⟩
    rw [hb i,LinearMap.smul_apply,smul_eq_mul]
    change a i * D v (j i) = _
    rw [e,Pi.smul_apply,smul_eq_mul,mul_left_comm]
  have hw' (i) : w i ≠ 0 := by
    intro hi
    apply hn i
    apply LinearMap.ext
    intro v
    obtain ⟨c,hc⟩ := hw v
    rw [hc i, hi,mul_zero,LinearMap.zero_apply]
  let B : Fin 4 → Module.Dual K (Fin 3 → K) := Fin.cons (b 0) (fun l => LinearMap.proj l)
  have frm : Framed B := frame_of_separating fun v hv => funext fun l =>
    by simpa [B] using hv l.succ
  apply frm.rescale
  intro i
  refine ⟨0,w i / w 0, div_ne_zero (hw' i) (hw' 0),?_⟩
  apply LinearMap.ext
  intro v
  obtain ⟨c,hc⟩ := hw v
  simp only [B,Fin.cons_zero,LinearMap.smul_apply,smul_eq_mul,hc]
  rw [mul_left_comm (w i / w 0), div_mul_cancel₀ _ (hw' 0)]

/-- The number of faces containing a label. Under the grid hypothesis
one means a centroid, two an edge point and three a corner. -/
def incidences (p : Fin n → Fin 4 → ℕ) (x : Fin n) :=
  (univ.filter fun i => p x i = 0).card

def score (p : Fin n → Fin 4 → ℕ) (r : Fin 4 → Fin n → Fin 2)
    (i : Fin 4) (j : Fin 2) : ℤ :=
  let s := level p r i j
  3 * (s.card : ℤ) + 3 * ((s.filter fun x => incidences p x = 1).card : ℤ) -
    ((s.filter fun x => incidences p x = 3).card : ℤ) - 72

private def contribution (p : Fin n → Fin 4 → ℕ) (x : Fin n) : ℤ :=
  3 + (if incidences p x = 1 then 3 else 0) - (if incidences p x = 3 then 1 else 0)

private theorem count (grid : ∀ x, ∑ i, p x i = 3) (x) :
    (incidences p x : ℤ) * contribution p x = 6 := by
  have le : incidences p x ≤ 4 := by
    simpa using card_filter_le (univ : Finset (Fin 4)) (fun i => p x i = 0)
  have pos : 0 < incidences p x := by
    by_contra! h
    have hh (i) : 1 ≤ p x i := by
      by_contra! hi
      have hpos : 0 < incidences p x := card_pos.mpr
        ⟨i,mem_filter.mpr ⟨mem_univ _, by omega⟩⟩
      omega
    have ht := sum_le_sum (s := univ) (fun i _ => hh i)
    simp [grid] at ht
  have ht : incidences p x ≠ 4 := by
    intro h
    have full : univ.filter (fun i => p x i = 0) = univ :=
      eq_of_subset_of_card_le (filter_subset _ _) (by simpa using h.ge)
    have h0 (i) : p x i = 0 := (mem_filter.mp ((by rw [full]; exact mem_univ i) :
      i ∈ univ.filter fun j => p x j = 0)).2
    have a := grid x
    simp [h0] at a
  unfold contribution
  interval_cases hv : incidences p x <;> norm_num
  contradiction

private theorem sum_level (s : Finset (Fin n)) :
    ∑ x ∈ s, contribution p x =
      3 * (s.card : ℤ) + 3 * ((s.filter fun x => incidences p x = 1).card : ℤ)
        - ((s.filter fun x => incidences p x = 3).card : ℤ) := by
  simp only [contribution, sum_sub_distrib, sum_add_distrib, ← sum_filter, sum_const,
    nsmul_eq_mul, mul_one]
  ring

/-- Counting the eight binary levels gives an exact identity on the
original labels, without hypotheses on their masses. -/
theorem score_identity (grid : ∀ x, ∑ i, p x i = 3) (r : Fin 4 → Fin n → Fin 2) :
    ∑ i, ∑ j, score p r i j = 6 * (n : ℤ) - 576 := by
  have h (i j) : score p r i j = (∑ x ∈ level p r i j, contribution p x) - 72 := by
    rw [sum_level]
    rfl
  have split (i) : ∑ j, ∑ x ∈ level p r i j, contribution p x =
      ∑ x ∈ face p i, contribution p x := by
    simp only [level,sum_filter]
    rw [sum_comm]
    simp
  simp only [h, sum_sub_distrib, split, sum_const, card_univ, Fintype.card_fin, face, sum_filter]
  rw [sum_comm]
  have he (x) : (∑ i, if p x i = 0 then contribution p x else 0) = 6 := by
    rw [← sum_filter, sum_const,nsmul_eq_mul]
    exact count grid x
  simp [he,mul_comm]

/-- A certificate from the edge census for a distinguished face.
The neighboring score bounds are needed only at scores at least −1.
In case of equality, two maximizers require incompatible loads at
the corner opposite the distinguished face. -/
def EdgeBounds (e : Fin 4 → ℤ) (i : Fin 4) (corner : ℕ) : Prop :=
  ∃ M : Fin 4 → ℤ,
    (∀ k, k ≠ i → -1 ≤ e k → e k ≤ M k) ∧
    e i + ∑ k ∈ univ.erase i, M k ≤ 6 ∧
    (e i + ∑ k ∈ univ.erase i, M k = 6 →
      (∃ k, k ≠ i ∧ (e k = M k → corner = 3)) ∧
      (∃ k, k ≠ i ∧ (e k = M k → corner = 6)))

private theorem face_bounds {e : Fin 4 → ℤ} (total : 6 ≤ ∑ i, e i)
    (cap : ∀ i, e i ≤ 4) (i : Fin 4) :
    -6 ≤ e i ∧ (e i ≤ -1 → ∀ k, k ≠ i → -1 ≤ e k) := by
  rw [← add_sum_erase univ e (mem_univ i)] at total
  constructor
  · have h := sum_le_card_nsmul (univ.erase i) e 4 (fun k _ => cap k)
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at h
    change (∑ k ∈ univ.erase i, e k) ≤ 12 at h
    omega
  intro hi k hk
  have hm : k ∈ univ.erase i := mem_erase.mpr ⟨hk,mem_univ _⟩
  rw [← add_sum_erase _ e hm] at total
  have h := sum_le_card_nsmul ((univ.erase i).erase k) e 4 (fun l _ => cap l)
  rw [card_erase_of_mem hm,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at h
  change (∑ l ∈ (univ.erase i).erase k, e l) ≤ 8 at h
  omega

/-- Reduction of the twenty-label bound to the two local score cuts
and the edge census. The enumeration of ordered tables is an input. -/
theorem twenty (grid : ∀ x, ∑ i, p x i = 3) (hn : 97 ≤ n)
    (cap : ∀ i j, score p r i j ≤ 2)
    (short : ∀ i j, (level p r i j).card ≤ 19 → score p r i j ≤ -3)
    (census : ∀ i j, (level p r i j).card ≤ 19 → -8 ≤ score p r i j →
      score p r i j ≤ -3 → -6 ≤ ∑ t, score p r i t →
      EdgeBounds (fun k => ∑ t, score p r k t) i (univ.filter fun x => p x i = 3).card) :
    ∀ i j, 20 ≤ (level p r i j).card := by
  let e (i) := ∑ j, score p r i j
  have total : 6 ≤ ∑ i, e i := by
    unfold e
    rw [score_identity grid]
    omega
  have cap' (i) : e i ≤ 4 := by
    unfold e
    rw [Fin.sum_univ_two]
    exact add_le_add (cap i 0) (cap i 1)
  intro i j
  by_contra! h
  have hshort := short i j (by omega)
  obtain ⟨lo,around⟩ := face_bounds total cap' i
  have bound : e i ≤ score p r i j + 2 := by
    unfold e
    rw [Fin.sum_univ_two]
    fin_cases j
    · exact add_le_add le_rfl (cap i 1)
    · rw [add_comm]
      exact add_le_add le_rfl (cap i 0)
  have adj := around (by omega)
  obtain ⟨M,hM,le,he⟩ := census i j (by omega) (by omega) hshort lo
  have hle (k) (hk : k ∈ univ.erase i) : e k ≤ M k :=
    hM k (mem_erase.mp hk).1 (adj k (mem_erase.mp hk).1)
  rw [← add_sum_erase univ e (mem_univ i)] at total
  change e i + _ ≤ _ at le
  have sat := le_antisymm le (total.trans (add_le_add le_rfl (sum_le_sum hle)))
  have eq := (sum_eq_sum_iff_of_le hle).mp (le_antisymm (sum_le_sum hle) (by omega))
  obtain ⟨⟨k,hk,h3⟩,l,hl,h6⟩ := he sat
  have := h3 (eq k (mem_erase.mpr ⟨hk,mem_univ _⟩))
  have := h6 (eq l (mem_erase.mpr ⟨hl,mem_univ _⟩))
  omega

/-- Three nonconstant integral affine functions on the standard cube
with values adding to three. Face center integrality is precisely the
evenness of each sum of two slopes. -/
structure CubeReadings (a : Fin 3 → ℤ) (d : Fin 3 → Fin 3 → ℤ) : Prop where
  positive : ∀ i (v : Fin 3 → Bool), 0 ≤ a i + ∑ j, if v j then d i j else 0
  total : ∀ v : Fin 3 → Bool, ∑ i, (a i + ∑ j, if v j then d i j else 0) = 3
  varies : ∀ i, ∃ j, d i j ≠ 0
  centers : ∀ i k, 2 ∣ ∑ j, if j = k then 0 else d i j

private theorem slopes (x y z : ℤ) (nz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (u : 2 ∣ y + z) (v : 2 ∣ x + z) (w : 2 ∣ x + y) :
    2 ≤ |x| + |y| + |z| ∧
      (|x| + |y| + |z| ≤ 2 → (x + y + z) % 4 = 2) := by
  have reduced (r : ℤ) : r ≤ |r| ∧ -r ≤ |r| :=
    ⟨le_abs_self _, neg_le_abs _⟩
  have hx := reduced x
  have hy := reduced y
  have hz := reduced z
  by_cases h : |x| + |y| + |z| ≤ 2
  · have zero : x = 0 ∨ y = 0 ∨ z = 0 := by omega
    have ex : 2 ∣ x := by rcases zero with h | h | h <;> omega
    have ey : 2 ∣ y := by omega
    have ez : 2 ∣ z := by omega
    have eq : x + y + z = 2 ∨ x + y + z = -2 := by
      rcases nz with h | h | h <;> omega
    omega
  omega

/-- The cube in the twenty-label analysis cannot carry the three
surviving triangle coordinates. This uses all face centers. -/
theorem no_cube {a : Fin 3 → ℤ} {d : Fin 3 → Fin 3 → ℤ}
    (h : CubeReadings a d) : False := by
  let m (i) := 2 * a i + ∑ j, d i j
  have bound (i) : 2 ≤ m i ∧ (m i ≤ 2 → (∑ j, d i j) % 4 = 2) := by
    have nz : d i 0 ≠ 0 ∨ d i 1 ≠ 0 ∨ d i 2 ≠ 0 := by
      obtain ⟨j,hj⟩ := h.varies i
      fin_cases j
      · exact .inl hj
      · exact .inr (.inl hj)
      · exact .inr (.inr hj)
    have hp := slopes (d i 0) (d i 1) (d i 2) nz
      (by simpa [Fin.sum_univ_succ] using h.centers i 0)
      (by simpa [Fin.sum_univ_succ] using h.centers i 1)
      (by simpa [Fin.sum_univ_succ] using h.centers i 2)
    have hv := h.positive i (fun j => decide (d i j < 0))
    have he (x : ℤ) : 2 * (if x < 0 then x else 0) = x - |x| := by
      split
      · rw [abs_of_neg (by assumption)]
        omega
      · rw [abs_of_nonneg (by omega)]
        omega
    have le := mul_le_mul_of_nonneg_left hv (show (0 : ℤ) ≤ 2 by decide)
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty, sum_empty, add_zero,
      decide_eq_true_eq, mul_add, he, mul_zero, Fin.succ_zero_eq_one, Fin.reduceSucc] at le
    simp only [m,Fin.sum_univ_succ,Finset.univ_eq_empty, sum_empty,add_zero,Fin.succ_zero_eq_one, Fin.reduceSucc]
    omega
  have h0 := h.total (fun _ => false)
  have h1 := h.total (fun _ => true)
  have b0 := bound 0
  have b1 := bound 1
  have b2 := bound 2
  simp [Fin.sum_univ_succ,m] at h0 h1 b0 b1 b2
  omega

/-- The large-level implication and the twenty-label cube reduction are
geometric inputs. The latter only needs to produce the three affine
readings and their arithmetic conditions. -/
theorem rational_levels (large : ∀ i j, 20 ≤ (level p r i j).card)
    (above : ∀ i j, 21 ≤ (level p r i j).card → RationalFace X Y (level p r i j))
    (model : ∀ i j, (level p r i j).card = 20 → ¬ RationalFace X Y (level p r i j) →
      ∃ a d, CubeReadings a d) : ∀ i j, RationalFace X Y (level p r i j) := by
  intro i j
  by_cases h : 21 ≤ (level p r i j).card
  · exact above i j h
  by_contra hbad
  have := large i j
  obtain ⟨a,d,hc⟩ := model i j (by omega) hbad
  exact no_cube hc

/-- Conditional four-face exclusion with the census and local geometric
inputs isolated. -/
theorem excluded_of_census {X : Fin n → Fin 3 → ℚ} (peak : Peak K n 3 2)
    (grid : ∀ x, ∑ i, p x i = 3) (hp : GridReadings X p) (hn : 97 ≤ n)
    (adm : Admissible X Y) (hr : Readings X Y p r b)
    (cap : ∀ i j, score p r i j ≤ 2)
    (short : ∀ i j, (level p r i j).card ≤ 19 → score p r i j ≤ -3)
    (census : ∀ i j, (level p r i j).card ≤ 19 → -8 ≤ score p r i j →
      score p r i j ≤ -3 → -6 ≤ ∑ t, score p r i t →
      EdgeBounds (fun k => ∑ t, score p r k t) i (univ.filter fun x => p x i = 3).card)
    (above : ∀ i j, 21 ≤ (level p r i j).card → RationalFace X Y (level p r i j))
    (model : ∀ i j, (level p r i j).card = 20 → ¬ RationalFace X Y (level p r i j) →
      ∃ a d, CubeReadings a d) : False :=
  excluded peak grid hp adm hr (rational_levels (twenty grid hn cap short census) above model)

end Zakharov.Six.BinaryFaces
