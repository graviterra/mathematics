import TetraStereo.Combinatorics.ZakharovSixThree

/-!
# Specialization in different frames on overlapping supports

The same rational projection of the coefficient field is used everywhere.
On a label with rational second height, all upper triangular frames with
first column (1,0) return exactly the same answer after inversion. This
allows arbitrarily many directions, grouped in pairs.
-/

noncomputable section
namespace Zakharov.Six
variable {K : Type*} [Field K] [CharZero K] {ι P : Type} [Fintype ι]

/-- A sufficient compatibility test only at shared labels. -/
def AgreesAt (Y : ι → Fin 2 → K) (i : ι) (u v : Row K) : Prop :=
  ∀ f : K →ₗ[ℚ] ℚ, f 1 = 1 → det (imageRow f u) (imageRow f v) ≠ 0 →
    replace f u v Y i = project f Y i

omit [Fintype ι] in
theorem agrees_rational {Y : ι → Fin 2 → K} {i : ι} {x : Fin 2 → ℚ}
    (hx : ∀ j, Y i j = (x j : K)) (u v : Row K) : AgreesAt Y i u v := by
  intro f hf hd
  rw [replace_fixed hd hx]
  ext j
  exact (show f (Y i j) = x j by rw [hx, project_rat f hf]).symm

omit [Fintype ι] in
theorem agrees_triangular {Y : ι → Fin 2 → K} {i : ι}
    (h : ∃ q : ℚ, Y i 1 = (q : K)) (a b : K) : AgreesAt Y i (1,a) (0,b) := by
  obtain ⟨q, hq⟩ := h
  intro f hf hd
  have hm (c : K) : f (c * q) = f c * q := by
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  have he : project f (frame (1,a) (0,b) ∘ Y) i =
      frame (imageRow f (1,a)) (imageRow f (0,b)) (project f Y i) := by
    ext j
    fin_cases j <;> simp [frame, read, imageRow, project, hq, hf, hm, project_rat f hf]
  unfold replace
  rw [Function.comp_apply, he, back_frame hd]


open MvPolynomial in
theorem many_det {S : Type*} [Finite S] (u v : S → Row K) (hd : ∀ s, det (u s) (v s) ≠ 0)
    (t w : S → K) (ht : ∀ s, t s ≠ 0) (hw : ∀ s, w s ≠ 0) :
    ∃ f : K →ₗ[ℚ] ℚ, f 1 = 1 ∧ ∀ s, det (imageRow f (u s)) (imageRow f (v s)) ≠ 0 ∧
      f (t s) ≠ 0 ∧ f (w s) ≠ 0 := by
  letI := Fintype.ofFinite S
  let p : MvPolynomial K ℚ := ∏ s, (X (u s).1 * X (v s).2 - X (u s).2 * X (v s).1) *
    (X (t s) * X (w s))
  have hp : aeval (id : K → K) p ≠ 0 := by
    simp only [p, map_prod, map_mul, map_sub, aeval_X, id_eq]
    exact Finset.prod_ne_zero_iff.mpr fun s _ => mul_ne_zero (hd s) (mul_ne_zero (ht s) (hw s))
  obtain ⟨f, hf, hr⟩ := avoidPolynomial p hp
  simp only [p, map_prod, map_mul, map_sub, eval_X, Finset.prod_ne_zero_iff,
    Finset.mem_univ, forall_true_left, ne_eq, mul_eq_zero, not_or] at hr
  exact ⟨f, hf, hr⟩



variable {X : ι → P → ℚ} {Y : ι → Fin 2 → K}

theorem weight_congr {E : Type*} [AddCommGroup E] [Module ℚ E]
    {U V : ι → Fin 2 → E} {s : Finset ι} {d : ι → ℚ}
    (hd : OnBase X s d) (he : ∀ i ∈ s, U i = V i) : weight U d = weight V d := by
  rw [weight_eq_sum, weight_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ s
  · rw [he i hi]
  · rw [hd.1 i hi, zero_smul, zero_smul]

/-- Agreement is needed only where two frames actually meet. -/
theorem replace_overlaps {S : Type*} [Finite S] (s : S → Finset ι)
    (u v : S → Row K) (hd : ∀ a, det (u a) (v a) ≠ 0)
    (hp : ∀ a, Primary (OnBase X (s a)) (frame (u a) (v a) ∘ Y))
    (hc : ∀ a b i, i ∈ s a → i ∈ s b →
      (u a = u b ∧ v a = v b) ∨ (AgreesAt Y i (u a) (v a) ∧ AgreesAt Y i (u b) (v b))) :
    ∃ Z : ι → Fin 2 → ℚ, (∀ i (x : Fin 2 → ℚ), (∀ j, Y i j = (x j : K)) → Z i = x) ∧
      ∀ a d, OnBase X (s a) d → Detects (OnBase X (s a)) Y d → weight Z d ≠ 0 := by
  classical
  choose t w ht hw hs using fun a => (hp a).witnesses
  obtain ⟨f, hf, ha⟩ := many_det u v hd t w ht hw
  let W a := replace f (u a) (v a) Y
  have agree (a b i) (hi : i ∈ s a) (hj : i ∈ s b) : W a i = W b i := by
    rcases hc a b i hi hj with ⟨h, h'⟩ | ⟨h, h'⟩
    · simp [W, h, h']
    exact (h f hf (ha a).1).trans (h' f hf (ha b).1).symm
  let Z (i : ι) := if h : ∃ a, i ∈ s a then W h.choose i else project f Y i
  have local_eq (a i) (hi : i ∈ s a) : Z i = W a i := by
    have hh : ∃ a, i ∈ s a := ⟨a, hi⟩
    exact (dif_pos hh).trans (agree _ _ _ hh.choose_spec hi)
  refine ⟨Z, ?_, ?_⟩
  · intro i x hx
    by_cases h : ∃ a, i ∈ s a
    · obtain ⟨a, hi⟩ := h
      rw [local_eq a i hi]
      exact replace_fixed (ha a).1 hx
    · ext j
      simp [Z, h, project, hx, project_rat f hf]
  intro a d he de hz
  rw [weight_congr he (local_eq a)] at hz
  apply hs a f hf (ha a).2.1 (ha a).2.2 d he (de.frame (hd a))
  unfold W replace at hz
  rw [reweight] at hz
  simpa only [frame_back (ha a).1, map_zero] using
    congrArg (frame (imageRow f (u a)) (imageRow f (v a))) hz



/-- Each pair of directions admits a triangular normalizing frame, including
the case in which one or both directions are vertical. -/
theorem triangular_pair {p q : Row K} (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ a b : K, det (1,a) (0,b) ≠ 0 ∧ Aligned (1,a) (0,b) p ∧ Aligned (1,a) (0,b) q := by
  have vertical (a b : K) (hb : b ≠ 0) {r : Row K} (hr : r ≠ 0) (hr' : r.1 = 0) :
      Aligned (1,a) (0,b) r :=
    (aligned_right _ _).parallel (by simp [hb]) hr (by simp [det, hr'])
  have slope (b : K) {r : Row K} (h : r.1 ≠ 0) :
      Aligned (1,r.2 / r.1) (0,b) r :=
    (aligned_left _ _).parallel (by simp) (fun e => h (congrArg Prod.fst e))
      (by simp [det, div_mul_cancel₀ _ h])
  by_cases h : p.1 = 0
  · by_cases k : q.1 = 0
    · exact ⟨0, 1, by simp [det], vertical _ _ one_ne_zero hp h, vertical _ _ one_ne_zero hq k⟩
    exact ⟨q.2/q.1, 1, by simp [det], vertical _ _ one_ne_zero hp h, slope _ k⟩
  by_cases k : q.1 = 0
  · exact ⟨p.2/p.1, 1, by simp [det], slope _ h, vertical _ _ one_ne_zero hq k⟩
  by_cases he : q.2/q.1 = p.2/p.1
  · exact ⟨p.2/p.1, 1, by simp [det], slope _ h, he ▸ slope 1 k⟩
  refine ⟨p.2/p.1, q.2/q.1 - p.2/p.1, by simpa [det] using sub_ne_zero.mpr he,
    slope _ h, 1, 1, q.1⁻¹, .inl one_ne_zero, inv_ne_zero k, fun x => ?_⟩
  simp [read, div_eq_mul_inv]
  have hi := inv_mul_cancel₀ k
  linear_combination -x 0 * hi



abbrev Supports (X : ι → P → ℚ) := {s : Finset ι // Active X s}

/-- A group can use two arbitrary directions. Different groups need only a
rational second coordinate on the labels they share. The first coordinate
may be irrational there. -/
theorem grouped {G : Type*} (adm : Local X Y) (group : Supports X → G)
    (p q : G → Row K) (hp : ∀ g, p g ≠ 0) (hq : ∀ g, q g ≠ 0)
    (cover : ∀ s : Supports X, Reads (OnBase X s.val) Y (p (group s)) ∨
      Reads (OnBase X s.val) Y (q (group s)))
    (overlap : ∀ s t : Supports X, group s ≠ group t →
      ∀ i ∈ s.val, i ∈ t.val → ∃ c : ℚ, Y i 1 = (c : K)) :
    ∃ Z : ι → Fin 2 → ℚ, (∀ i (x : Fin 2 → ℚ), (∀ j, Y i j = (x j : K)) → Z i = x) ∧
      ∀ w : Comparison ι, weight X (delta w) = 0 → weight Z (delta w) ≠ 0 := by
  classical
  choose a b hd h₁ h₂ using fun g => triangular_pair (hp g) (hq g)
  let u (s : Supports X) : Row K := (1, a (group s))
  let v (s : Supports X) : Row K := (0, b (group s))
  have pri (s : Supports X) : Primary (OnBase X s.val) (frame (u s) (v s) ∘ Y) := by
    rcases cover s with h | h
    · exact h.primary (h₁ _)
    · exact h.primary (h₂ _)
  have hc (s t : Supports X) (i : ι) (hi : i ∈ s.val) (hj : i ∈ t.val) :
      (u s = u t ∧ v s = v t) ∨ (AgreesAt Y i (u s) (v s) ∧ AgreesAt Y i (u t) (v t)) := by
    by_cases he : group s = group t
    · exact .inl (by simp [u, v, he])
    have h := overlap s t he i hi hj
    exact .inr ⟨agrees_triangular h _ _, agrees_triangular h _ _⟩
  obtain ⟨Z, hz, hZ⟩ := replace_overlaps Subtype.val u v (fun s => hd (group s)) pri hc
  exact ⟨Z, hz, fun w hw => hZ ⟨used w, w, rfl, hw⟩ _ (delta_base w X hw) (adm w hw)⟩

theorem bound_pair {n : ℕ} {X : Fin n → Fin 4 → ℚ} {Z : Fin n → Fin 2 → ℚ}
    (hz : ∀ w : Comparison (Fin n), weight X (delta w) = 0 → weight Z (delta w) ≠ 0) :
    n ≤ L 6 := by
  let e : Fin 4 ⊕ Fin 2 ≃ Fin 6 := finSumFinEquiv
  apply intrinsic_bound (fun i j => Sum.elim (X i) (Z i) (e.symm j))
  intro w hw
  apply hz w
  · ext j
    simpa [weight] using congrFun hw (e (.inl j))
  · ext j
    simpa [weight] using congrFun hw (e (.inr j))

theorem six_grouped {G : Type*} {n : ℕ} {X : Fin n → Fin 4 → ℚ} {Y : Fin n → Fin 2 → K}
    (adm : Admissible X Y) (group : Supports X → G)
    (p q : G → Row K) (hp : ∀ g, p g ≠ 0) (hq : ∀ g, q g ≠ 0)
    (cover : ∀ s : Supports X, Reads (OnBase X s.val) Y (p (group s)) ∨
      Reads (OnBase X s.val) Y (q (group s)))
    (overlap : ∀ s t : Supports X, group s ≠ group t →
      ∀ i ∈ s.val, i ∈ t.val → ∃ c : ℚ, Y i 1 = (c : K)) : n ≤ L 6 := by
  obtain ⟨_, _, hz⟩ := grouped adm.localTest group p q hp hq cover overlap
  exact bound_pair hz


end Zakharov.Six
