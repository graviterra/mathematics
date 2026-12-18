import TetraStereo.Combinatorics.ZakharovSixCritical

/-!
# Quotient directions selected inside a prescribed subspace

The height images of the relations need not be small. Even if they span
the whole space, a particular comparison may already have a separating
test that ignores all the proposed quotient directions. Only the other
comparisons need a new row.
-/

noncomputable section
namespace Zakharov.Six

variable {K : Type} [Field K] [CharZero K] {n h k : ℕ}

/-- The field span of the height images contains V, in dual form. -/
def Reaches (X : Fin n → Fin h → ℚ) (Y : Fin n → Fin k → K)
    (s : Finset (Fin n)) (V : Submodule K (Fin k → K)) : Prop :=
  ∀ g : Module.Dual K (Fin k → K), (∀ d, OnBase X s d → g (weight Y d) = 0) →
    ∀ v ∈ V, g v = 0

/-- A local detector that already factors through the quotient by V. -/
def DetectsOff (X : Fin n → Fin h → ℚ) (Y : Fin n → Fin k → K)
    (s : Finset (Fin n)) (V : Submodule K (Fin k → K)) (d : Fin n → ℚ) : Prop :=
  ∃ g : Module.Dual K (Fin k → K), (∀ v ∈ V, g v = 0) ∧
    (∀ e, OnBase X s e → ∃ q : ℚ, g (weight Y e) = (q : K)) ∧ g (weight Y d) ≠ 0

/-- An actual mixed comparison, not just a dependence of the columns. -/
def Exposed (X : Fin n → Fin h → ℚ) (Y : Fin n → Fin k → K)
    (V : Submodule K (Fin k → K)) (w : Comparison (Fin n)) : Prop :=
  weight X (delta w) = 0 ∧ Reaches X Y (used w) V ∧
    ¬ DetectsOff X Y (used w) V (delta w)

variable {X : Fin n → Fin h → ℚ} {Y : Fin n → Fin (k+1) → K}
  {V : Submodule K (Fin (k+1) → K)}

/-- A single quotient retains any detector vanishing on v. -/
theorem compress_along {v : Fin (k+1) → K} (hv : v ≠ 0)
    (safe : ∀ w, weight X (delta w) = 0 →
      ∃ g : Module.Dual K (Fin (k+1) → K), g v = 0 ∧
        (∀ d, OnBase X (used w) d → ∃ q : ℚ, g (weight Y d) = (q : K)) ∧
        g (weight Y (delta w)) ≠ 0) :
    ∃ P : (Fin (k+1) → K) →ₗ[K] (Fin k → K), P v = 0 ∧ Admissible X (P ∘ Y) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  let a : Module.Dual K (Fin (k+1) → K) := LinearMap.proj j
  have ha : a v ≠ 0 := hj
  obtain ⟨P, Q, hQ⟩ := kernel_coordinates a (fun h => ha (by rw [h, LinearMap.zero_apply]))
  let R := LinearMap.id (R := K) - a.smulRight ((a v)⁻¹ • v)
  have er (y) : R y = y - (a y * (a v)⁻¹) • v := by simp [R, smul_smul]
  have recov (y) : Q (P (R y)) = R y := by
    apply hQ
    rw [er, map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ ha, mul_one, sub_self]
  refine ⟨P.comp R, ?_, Local.admissible ?_⟩
  · rw [LinearMap.comp_apply, er, mul_inv_cancel₀ ha, one_smul, sub_self, map_zero]
  intro w hw
  obtain ⟨g, hg, hq, hn⟩ := safe w hw
  have val (d) : (g.comp Q) (weight (P.comp R ∘ Y) d) = g (weight Y d) := by
    rw [weight_linear, LinearMap.comp_apply, LinearMap.comp_apply, recov, er, map_sub,
      map_smul, hg, smul_zero, sub_zero]
  refine ⟨g.comp Q, fun d hd => ?_, ?_⟩
  · rw [val]
    exact hq d hd
  rw [val]
  exact hn

/-- If no comparison is exposed to V, discard a line in V. A different
normal may repair the detector on each support missing V. -/
theorem compress_inside (adm : Admissible X Y) (hv : V ≠ ⊥)
    (safe : ∀ w, ¬ Exposed X Y V w) :
    ∃ v ∈ V, v ≠ 0 ∧ ∃ P : (Fin (k+1) → K) →ₗ[K] (Fin k → K),
      P v = 0 ∧ Admissible X (P ∘ Y) := by
  let S := {s : Finset (Fin n) // ¬ Reaches X Y s V}
  have ex (s : S) : ∃ g : Module.Dual K (Fin (k+1) → K),
      (∀ d, OnBase X s.val d → g (weight Y d) = 0) ∧ ∃ v ∈ V, g v ≠ 0 := by
    have hn := s.property
    unfold Reaches at hn
    push_neg at hn
    exact hn
  choose g hg hn using ex
  obtain ⟨x,hx,hz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hv
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hz
  let b (s : Option S) : Module.Dual K (Fin (k+1) → K) := s.elim (LinearMap.proj j) g
  have hb (s) : ∃ v ∈ V, b s v ≠ 0 := by
    cases s with
    | none => exact ⟨x,hx,hj⟩
    | some i => exact hn i
  letI : Infinite K := Infinite.of_injective (fun n : ℕ => (n : K)) Nat.cast_injective
  obtain ⟨v,hv',hnz⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists V b hb
  have nz : v ≠ 0 := fun h => hnz none (by rw [h, map_zero])
  refine ⟨v,hv',nz,compress_along nz ?_⟩
  intro w hw
  by_cases h : Reaches X Y (used w) V
  · have det : DetectsOff X Y (used w) V (delta w) :=
      Classical.byContradiction fun nd => safe w ⟨hw,h,nd⟩
    obtain ⟨f,hf,hq,hd⟩ := det
    exact ⟨f,hf v hv',hq,hd⟩
  let i : S := ⟨used w,h⟩
  have hi : g i v ≠ 0 := hnz (some i)
  obtain ⟨f,hf,hd⟩ := adm.localTest w hw
  let l := f - (f v / g i v) • g i
  have val (d) (he : OnBase X (used w) d) : l (weight Y d) = f (weight Y d) := by
    simp [l, hg i d he]
  refine ⟨l, ?_, fun d he => ?_, ?_⟩
  · simp [l, div_mul_cancel₀ _ hi]
  · rw [val d he]
    exact hf d he
  rw [val _ (delta_base w _ hw)]
  exact hd

/-- Strengthens the full-span test at every proposed rational row. -/
theorem Peak.exposed (p : Peak K n h k) (adm : Admissible X Y)
    (r : Fin n → ℚ) (hv : V ≠ ⊥) :
    ∃ w, Exposed (augmented X r) Y V w := by
  by_contra! hh
  have a : Admissible (augmented X r) Y := restrict_base adm (fun _ _ h => augmented_base h)
  obtain ⟨_,_,_,_,_,ha⟩ := compress_inside a hv hh
  exact p.higher ⟨_,_,ha⟩

end Zakharov.Six
