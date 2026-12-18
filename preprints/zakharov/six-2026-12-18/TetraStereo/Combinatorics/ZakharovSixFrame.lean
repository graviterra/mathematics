import TetraStereo.Combinatorics.ZakharovSixDirections
import TetraStereo.Combinatorics.ZakharovSixPolynomial
import Mathlib.Data.Fin.VecNotation

/-!
# Two heights with fixed rational labels

Apply a common change of frame, specialize through a rational linear
functional and undo the specialized frame. This keeps every label with
rational heights fixed, even across overlapping supports.
-/

noncomputable section
namespace Zakharov.Six
variable {K : Type*} [Field K]

abbrev Row (K : Type*) := K × K

def read (u : Row K) (x : Fin 2 → K) := u.1 * x 0 + u.2 * x 1

def det (u v : Row K) := u.1 * v.2 - u.2 * v.1

def frame (u v : Row K) : (Fin 2 → K) →ₗ[K] (Fin 2 → K) where
  toFun x := ![read u x, read v x]
  map_add' x y := by ext i; fin_cases i <;> simp [read] <;> ring
  map_smul' t x := by ext i; fin_cases i <;> simp [read] <;> ring

def back (u v : Row K) : (Fin 2 → K) →ₗ[K] (Fin 2 → K) :=
  (det u v)⁻¹ • frame (v.2, -u.2) (-v.1, u.1)

theorem back_frame {u v : Row K} (h : det u v ≠ 0) (x : Fin 2 → K) :
    back u v (frame u v x) = x := by
  ext i
  unfold det at h
  fin_cases i <;> simp [back, frame, read, det] <;> field_simp <;> ring

theorem frame_back {u v : Row K} (h : det u v ≠ 0) (x : Fin 2 → K) :
    frame u v (back u v x) = x := by
  ext i
  unfold det at h
  have hi := inv_mul_cancel₀ h
  fin_cases i <;> simp [back, frame, read, det]
  · linear_combination x 0 * hi
  · linear_combination x 1 * hi

variable [CharZero K] {ι P : Type} [Fintype ι]

theorem reweight (T : (Fin 2 → K) →ₗ[K] (Fin 2 → K)) (Y : ι → Fin 2 → K) (e : ι → ℚ) :
    weight (T ∘ Y) e = T (weight Y e) := by
  rw [weight_eq_sum, weight_eq_sum]
  change _ = (T.restrictScalars ℚ) _
  rw [map_sum]
  simp [map_smul]

theorem Detects.frame {R : (ι → ℚ) → Prop} {Y : ι → Fin 2 → K} {e : ι → ℚ}
    {u v : Row K} (h : Detects R Y e) (hd : det u v ≠ 0) :
    Detects R (frame u v ∘ Y) e := by
  obtain ⟨g, hg, ne⟩ := h
  refine ⟨g.comp (back u v), ?_, ?_⟩
  · intro d hd'
    rw [LinearMap.comp_apply, reweight, back_frame hd]
    exact hg d hd'
  · rw [LinearMap.comp_apply, reweight, back_frame hd]
    exact ne

def imageRow (f : K →ₗ[ℚ] ℚ) (u : Row K) : Row ℚ := (f u.1, f u.2)

theorem read_rat (f : K →ₗ[ℚ] ℚ) (u : Row K) (x : Fin 2 → ℚ) :
    f (read u (fun j => (x j : K))) = read (imageRow f u) x := by
  have hm (c : K) (q : ℚ) : f (c * q) = f c * q := by
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  simp [read, imageRow, hm]

def replace (f : K →ₗ[ℚ] ℚ) (u v : Row K) (Y : ι → Fin 2 → K) :=
  back (imageRow f u) (imageRow f v) ∘ project f (frame u v ∘ Y)

omit [Fintype ι] in
theorem replace_fixed {u v : Row K} {f : K →ₗ[ℚ] ℚ}
    (hd : det (imageRow f u) (imageRow f v) ≠ 0)
    {Y : ι → Fin 2 → K} {i : ι} {x : Fin 2 → ℚ} (hx : ∀ j, Y i j = (x j : K)) :
    replace f u v Y i = x := by
  have hh : project f (frame u v ∘ Y) i = frame (imageRow f u) (imageRow f v) x := by
    ext j
    fin_cases j <;> simp [project, frame, funext hx, read_rat]
  exact (congrArg (back (imageRow f u) (imageRow f v)) hh).trans (back_frame hd x)


/-- Arbitrarily many projectively rational directions in a common frame.
All original rational height pairs survive, as do all detectable relations. -/
theorem replace_family {S : Type*} [Finite S]
    (R : S → (ι → ℚ) → Prop) {Y : ι → Fin 2 → K} {u v : Row K} (hd : det u v ≠ 0)
    (pri : ∀ s, Primary (R s) (frame u v ∘ Y)) :
    ∃ Z : ι → Fin 2 → ℚ,
      (∀ i (x : Fin 2 → ℚ), (∀ j, Y i j = (x j : K)) → Z i = x) ∧
      (∀ s e, R s e → Detects (R s) Y e → weight Z e ≠ 0) := by
  choose t w ht hw h using fun s => (pri s).witnesses
  have ne : ∀ i, Sum.elim t w i ≠ 0 := by
    rintro (i|i)
    · exact ht i
    · exact hw i
  obtain ⟨f, hf, hm, ha⟩ := avoidDet (show u.1 * v.2 - u.2 * v.1 ≠ 0 from hd) _ ne
  have hd' : det (imageRow f u) (imageRow f v) ≠ 0 := hm
  refine ⟨replace f u v Y, fun _ _ => replace_fixed hd', ?_⟩
  intro s e he de hz
  apply h s f hf (ha (.inl s)) (ha (.inr s)) e he (de.frame hd)
  unfold replace at hz
  rw [reweight] at hz
  simpa only [frame_back hd', map_zero] using congrArg (frame (imageRow f u) (imageRow f v)) hz

/-- Covers may include inactive sets and have arbitrary overlaps. -/
theorem replace_cover {X : ι → P → ℚ} {Y : ι → Fin 2 → K} {u v : Row K}
    (hd : det u v ≠ 0) (adm : Local X Y)
    (cov : ∀ s, Active X s → ∃ t, s ⊆ t ∧ Primary (OnBase X t) (frame u v ∘ Y)) :
    ∃ Z : ι → Fin 2 → ℚ,
      (∀ i (x : Fin 2 → ℚ), (∀ j, Y i j = (x j : K)) → Z i = x) ∧
      (∀ w : Comparison ι, weight X (delta w) = 0 → weight Z (delta w) ≠ 0) := by
  classical
  have hp (s : {s // Active X s}) : Primary (OnBase X s.val) (frame u v ∘ Y) := by
    obtain ⟨t, hst, ht⟩ := cov s.val s.property
    exact ht.mono fun _ he => he.mono hst
  obtain ⟨Z, hz, hs⟩ := replace_family (fun s : {s // Active X s} => OnBase X s.val) hd hp
  exact ⟨Z, hz, fun w hw => hs ⟨used w, w, rfl, hw⟩ _ (delta_base w X hw) (adm w hw)⟩

theorem six_frame {n : ℕ} {X : Fin n → Fin 4 → ℚ} {Y : Fin n → Fin 2 → K}
    {u v : Row K} (hd : det u v ≠ 0) (adm : Admissible X Y)
    (cov : ∀ s, Active X s → ∃ t, s ⊆ t ∧ Primary (OnBase X t) (frame u v ∘ Y)) :
    n ≤ L 6 := by
  obtain ⟨Z, _, hz⟩ := replace_cover hd adm.localTest cov
  let e : Fin 4 ⊕ Fin 2 ≃ Fin 6 := finSumFinEquiv
  apply intrinsic_bound (fun i j => Sum.elim (X i) (Z i) (e.symm j))
  intro w hw
  apply hz w
  · ext j
    simpa [weight] using congrFun hw (e (.inl j))
  · ext j
    simpa [weight] using congrFun hw (e (.inr j))


end Zakharov.Six
