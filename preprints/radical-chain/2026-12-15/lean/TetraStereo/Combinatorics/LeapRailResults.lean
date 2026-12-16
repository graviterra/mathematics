import TetraStereo.Combinatorics.LeapRailReadings

/-! # One rational seed on a connected chain and two sharp joint degrees

The tests in Fits use the observed normalized squared projections, all
carrier signs, an initial rational value and the same quartic link between
successive rings. The joint fields in fixed_seed use every Cartesian
coordinate and every measured square in the given rational frame.
-/
namespace TetraStereo.Combinatorics.Universal.Rail
open HexagonStrip Patch.Fiber.Conic.Triple
open scoped IntermediateField
noncomputable section

private theorem nonsquare {ι : Type} {t : ι → ℝ} (F : Flips t)
    (nz : ∀ i, t i ≠ 0) (s : Finset ι) (hs : s.Nonempty) :
    ¬ ∃ q : ℚ, (q:ℝ)^2 = ∏ i ∈ s, t i ^ 2 := by
  classical
  obtain ⟨i,hi⟩ := hs
  obtain ⟨g,h⟩ := F.run (fun j => decide (j = i))
  have stable : Conj F.p g (∏ j ∈ s.erase i, t j) (∏ j ∈ s.erase i, t j) := by
    apply Conj.prod
    intro j hj
    simpa [signed,(Finset.mem_erase.mp hj).1] using h j
  have first : Conj F.p g (t i) (-t i) := by simpa [signed] using h i
  have change : Conj F.p g (∏ j ∈ s, t j) (-(∏ j ∈ s, t j)) := by
    rw [← Finset.mul_prod_erase _ t hi,← neg_mul]
    exact first.mul stable
  have none (q : ℚ) (e : (q:ℝ) = ∏ j ∈ s, t j) : False := by
    have e' := ((Conj.const q).eq change F.prime F.inj).mp e
    exact (Finset.prod_ne_zero_iff.mpr fun j _ => nz j : ∏ j ∈ s, t j ≠ 0) (by linarith)
  rintro ⟨q,hq⟩
  rw [Finset.prod_pow] at hq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hq with eq|eq
  · exact none q eq
  exact none (-q) (by rw [Rat.cast_neg,eq,neg_neg])

variable {n : ℕ}

theorem square_class_independent (s : Finset (Fin n × Fin 3)) (hs : s.Nonempty) :
    ¬ ∃ q : ℚ, (q:ℝ)^2 = ∏ z ∈ s, A z.1.val z.2 := by
  obtain ⟨F⟩ := chain_flips (Fin.val : Fin n → ℕ) Fin.val_injective
  simpa only [coord_sq] using nonsquare F (fun _ => (point_pos _ _).ne') s hs

def observedField (m : Fin n → V) :=
  fieldOf fun z : Fin n × Fin 6 => Chain.observed z.1 (m z.1) z.2

theorem observed_projectors (m : Fin n → V) : observedField m = projectors m := by
  simp only [observedField,Chain.observed_eq,← measurements_eq,measurements]

def weighted (m : Fin n → V) (r : Fin n → Fin 6) (w : Fin n → ℚ) :=
  ∑ i, (w i:ℝ) * Chain.observed i (m i) (r i)

theorem weighted_primitive {m : Fin n → V} (h : Fits m)
    (r : Fin n → Fin 6) (w : Fin n → ℚ) (hw : ∀ i, w i ≠ 0) :
    Degree (observedField m) (4^n) ∧
      (minpoly ℚ (weighted m r w)).natDegree = 4^n ∧
      ℚ⟮weighted m r w⟯ = observedField m := by
  rw [(fits_iff _).mp h]
  simpa only [weighted,observedField,Chain.observed_eq,measurements,Fintype.card_fin] using
    weighted_degree (Fin.val : Fin n → ℕ) Fin.val_injective r w hw

theorem oriented_primitive {m : Fin n → V} (h : Fits m) :
    let v := ∑ i, ∑ j, m i j
    Degree (coordinatesField m) (8^n) ∧
      (minpoly ℚ v).natDegree = 8^n ∧ ℚ⟮v⟯ = coordinatesField m := by
  rw [(fits_iff _).mp h]
  simpa only [Fintype.card_fin] using
    joint_coordinates (Fin.val : Fin n → ℕ) Fin.val_injective

theorem fixed_seed (n : ℕ) :
    (∀ a b : Chain.Address n, Chain.Present a → Chain.Present b →
      Relation.ReflTransGen (fun x y : Chain.Address n => 0 < Chain.bond x y) a b) ∧
    (∃! m : Fin n → V, Fits m) ∧
    ∀ m : Fin n → V, Fits m →
      (∀ i j, (minpoly ℚ (m i j)).natDegree = 2) ∧
      (∀ i r, (minpoly ℚ (Chain.observed i (m i) r)).natDegree = 4) ∧
      observedField m = projectors m ∧
      Degree (observedField m) (4^n) ∧
      Degree (coordinatesField m) (8^n) ∧
      (minpoly ℚ (∑ i, ∑ j, m i j)).natDegree = 8^n ∧
      ℚ⟮∑ i, ∑ j, m i j⟯ = coordinatesField m ∧
      ∀ r w, (∀ i, w i ≠ 0) →
        (minpoly ℚ (weighted m r w)).natDegree = 4^n ∧
        ℚ⟮weighted m r w⟯ = observedField m := by
  refine ⟨fun _ _ => Chain.connected,unique_field n,fun m hm => ?_⟩
  obtain ⟨d,b,g⟩ := oriented_primitive hm
  refine ⟨?_,?_,observed_projectors m,?_,d,b,g,fun r w hw => (weighted_primitive hm r w hw).2⟩
  · rw [(fits_iff _).mp hm]
    exact fun i j => single_coordinate i.val j
  · rw [(fits_iff _).mp hm]
    intro i r
    rw [Chain.observed_eq]
    exact single_reading i.val r
  exact (weighted_primitive hm (fun _ => 0) (fun _ => 1) (fun _ => one_ne_zero)).1

assert_kernel_only square_class_independent
assert_kernel_only observed_projectors
assert_kernel_only weighted_primitive
assert_kernel_only oriented_primitive
assert_kernel_only fixed_seed
end
end TetraStereo.Combinatorics.Universal.Rail
