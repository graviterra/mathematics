import TetraStereo.Combinatorics.ZakharovSixOverlap

/-!
# Rationalizing the overlap modulo the projection

A height can be made rational on a set of labels by a single affine
correction whenever its values on all rational projected relations there
are rational. This converts the overlap test to a statement about readings.
-/

noncomputable section
namespace Zakharov.Six

variable {K : Type*} [Field K] [CharZero K] {ι P : Type} [Fintype ι]

theorem factor_linear {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℚ U] [Module ℚ V] [Module ℚ W] (A : U →ₗ[ℚ] V) (B : U →ₗ[ℚ] W)
    (h : ∀ d, A d = 0 → B d = 0) :
    ∃ C : V →ₗ[ℚ] W, ∀ d, C (A d) = B d := by
  obtain ⟨g, hg⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  obtain ⟨C, hc⟩ := (B.comp g).exists_extend
  refine ⟨C, fun d => ?_⟩
  have eq : A (g (A.rangeRestrict d)) = A d :=
    congrArg Subtype.val (DFunLike.congr_fun hg (A.rangeRestrict d))
  have hb := h (g (A.rangeRestrict d) - d) (by rw [map_sub, eq, sub_self])
  rw [map_sub, sub_eq_zero] at hb
  exact (DFunLike.congr_fun hc (A.rangeRestrict d)).trans hb

def combine {E : Type*} [AddCommGroup E] [Module ℚ E] (x : ι → E) : (ι → ℚ) →ₗ[ℚ] E where
  toFun d := ∑ i, d i • x i
  map_add' d e := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a d := by simp [Finset.smul_sum, mul_smul]

theorem combine_apply {E : Type*} [AddCommGroup E] [Module ℚ E] (x : ι → E) (d : ι → ℚ) :
    combine x d = ∑ i, d i • x i := rfl

theorem combine_single {E : Type*} [AddCommGroup E] [Module ℚ E] [DecidableEq ι]
    (x : ι → E) (i : ι) : combine x (Pi.single i 1) = x i := by
  simp [combine_apply, Pi.single_apply, ite_smul]

open scoped Classical in
theorem correction {X : ι → P → ℚ} {s : Finset ι} {y : ι → K}
    (h : ∀ d, OnBase X s d → ∃ q : ℚ, combine y d = (q : K)) :
    ∃ C : (ℚ × (P → ℚ)) →ₗ[ℚ] K, ∀ i ∈ s, ∃ q : ℚ, y i - C (1, X i) = (q : K) := by
  obtain ⟨f, hf, _⟩ := avoidFinite (fun _ : Unit => (1 : K)) (fun _ => one_ne_zero)
  let outside : (ι → ℚ) →ₗ[ℚ] (ι → ℚ) := LinearMap.pi fun i =>
    if i ∈ s then 0 else LinearMap.proj i
  let A := (combine (fun _ : ι => (1 : ℚ))).prod (combine X)
  let residual : K →ₗ[ℚ] K := LinearMap.id - (Algebra.linearMap ℚ K).comp f
  have ker (d) (hd : A.prod outside d = 0) : (residual.comp (combine y)) d = 0 := by
    have hab : A d = 0 := congrArg Prod.fst hd
    have he : outside d = 0 := congrArg Prod.snd hd
    have hs : OnBase X s d := by
      refine ⟨fun i hi => ?_, ?_, ?_⟩
      · simpa [outside, hi] using congrFun he i
      · simpa [A, combine_apply] using congrArg Prod.fst hab
      · rw [weight_eq_sum]
        exact congrArg Prod.snd hab
    obtain ⟨q, hq⟩ := h d hs
    simp [hq, residual, project_rat f hf]
  obtain ⟨C, hc⟩ := factor_linear _ _ ker
  let inj : (ℚ × (P → ℚ)) →ₗ[ℚ] (ℚ × (P → ℚ)) × (ι → ℚ) := LinearMap.inl ℚ _ _
  refine ⟨C.comp inj, fun i hi => ⟨f (y i), ?_⟩⟩
  have out : outside (Pi.single i 1) = 0 := by
    ext j
    by_cases hj : j ∈ s
    · simp [outside, hj]
    · have ne : j ≠ i := fun e => hj (e.symm ▸ hi)
      simp [outside, hj, ne]
  have hh := hc (Pi.single i 1)
  simp only [LinearMap.prod_apply, Pi.prod, A, combine_single, out, LinearMap.comp_apply] at hh
  change y i - C ((1, X i), 0) = _
  rw [hh]
  simp [residual]


variable {X : ι → P → ℚ} {Y : ι → Fin 2 → K} {s : Finset ι}

theorem base_affine {d : ι → ℚ} (h : OnBase X s d) (C : (ℚ × (P → ℚ)) →ₗ[ℚ] K) :
    ∑ i, d i • C (1, X i) = 0 := by
  have hz : ∑ i, d i • ((1 : ℚ), X i) = 0 := by
    apply Prod.ext
    · change (LinearMap.fst ℚ ℚ (P → ℚ)) _ = 0
      simpa only [map_sum, map_smul, LinearMap.fst_apply, smul_eq_mul, mul_one] using h.2.1
    · change (LinearMap.snd ℚ ℚ (P → ℚ)) _ = 0
      simpa only [map_sum, map_smul, LinearMap.snd_apply, weight_eq_sum] using h.2.2
  simpa only [map_sum, map_smul, map_zero] using congrArg C hz

/-- Rationality on projected relations suffices even if none of the shared
entries themselves are rational. -/
theorem correct_second (h : ∀ d, OnBase X s d → ∃ q : ℚ, weight Y d 1 = (q : K)) :
    ∃ Z : ι → Fin 2 → K, (∀ i ∈ s, ∃ q : ℚ, Z i 1 = (q : K)) ∧
      ∀ t d, OnBase X t d → weight Z d = weight Y d := by
  obtain ⟨C, hc⟩ := correction (X := X) (s := s) (y := fun i => Y i 1) h
  refine ⟨fun i => ![Y i 0, Y i 1 - C (1, X i)], hc, ?_⟩
  intro t d hd
  ext j
  fin_cases j
  · rfl
  · simp [weight, smul_sub, Finset.sum_sub_distrib, base_affine hd C]

theorem Local.congr {Z : ι → Fin 2 → K} (h : Local X Y)
    (hw : ∀ t d, OnBase X t d → weight Z d = weight Y d) : Local X Z := by
  intro w hd
  obtain ⟨g, hg, ne⟩ := h w hd
  refine ⟨g, fun d he => ?_, ?_⟩
  · rw [hw _ _ he]
    exact hg d he
  rw [hw _ _ (delta_base w X hd)]
  exact ne

theorem Reads.congr {Z : ι → Fin 2 → K} {p : Row K} (h : Reads (OnBase X s) Y p)
    (hw : ∀ t d, OnBase X t d → weight Z d = weight Y d) : Reads (OnBase X s) Z p := by
  obtain ⟨c, hc, he⟩ := h
  refine ⟨c, hc, fun d hd => ?_⟩
  rw [hw _ _ hd]
  exact he d hd

theorem Local.frame {u v : Row K} (h : Local X Y) (hd : det u v ≠ 0) :
    Local X (frame u v ∘ Y) := fun w hw => (h w hw).frame hd

omit [CharZero K] in
theorem transform_row {u v : Row K} (hd : det u v ≠ 0) {p : Row K} (hp : p ≠ 0) :
    ∃ q : Row K, q ≠ 0 ∧ ∀ x, read q (frame u v x) = read p x := by
  let g := (LinearMap.proj (0 : Fin 2) : Module.Dual K (Fin 2 → K)).comp (frame p p)
  obtain ⟨q, hq⟩ := dual_read (g.comp (back u v))
  have h (x) : read q (frame u v x) = read p x := by
    rw [← hq, LinearMap.comp_apply, back_frame hd]
    rfl
  refine ⟨q, fun e => hp (Prod.ext ?_ ?_), h⟩
  · simpa [e, read] using (h ![1,0]).symm
  · simpa [e, read] using (h ![0,1]).symm

theorem Reads.transform {u v p q : Row K} {R : (ι → ℚ) → Prop} (h : Reads R Y p)
    (he : ∀ x, read q (frame u v x) = read p x) : Reads R (frame u v ∘ Y) q := by
  obtain ⟨c, hc, hh⟩ := h
  refine ⟨c, hc, fun d hd => ?_⟩
  rw [reweight, he]
  exact hh d hd



/-- A nonzero covector with rational values on all projected relations.
The zero reading of a nonzero covector is allowed. -/
def HasReading (X : ι → P → ℚ) (Y : ι → Fin 2 → K) (S : Finset ι) : Prop :=
  ∃ v : Row K, v ≠ 0 ∧ ∀ d, OnBase X S d → ∃ q : ℚ, read v (weight Y d) = (q : K)

theorem Active.hasReading (h : Active X s) (adm : Local X Y) : HasReading X Y s := by
  obtain ⟨w, rfl, hw⟩ := h
  obtain ⟨g, hg, hn⟩ := adm w hw
  obtain ⟨p, hp⟩ := dual_read g
  refine ⟨p, ?_, fun d hd => ?_⟩
  · intro e
    exact hn (by simp [hp, e, read])
  · rw [← hp]
    exact hg d hd

theorem HasReading.mono {t : Finset ι} (h : HasReading X Y t) (hs : s ⊆ t) :
    HasReading X Y s := by
  obtain ⟨v, ne, h⟩ := h
  exact ⟨v, ne, fun d hd => h d (hd.mono hs)⟩

/-- The union of all intersections between groups only needs one reading.
It may have arbitrarily many independent projected relations. -/
theorem cut {G : Type*} (adm : Local X Y) (group : Supports X → G)
    (p q : G → Row K) (hp : ∀ g, p g ≠ 0) (hq : ∀ g, q g ≠ 0)
    (cover : ∀ a : Supports X, Reads (OnBase X a.val) Y (p (group a)) ∨
      Reads (OnBase X a.val) Y (q (group a)))
    (overlap : ∀ a b : Supports X, group a ≠ group b → ∀ i ∈ a.val, i ∈ b.val → i ∈ s)
    (hr : HasReading X Y s) :
    ∃ Z : ι → Fin 2 → ℚ, ∀ w : Comparison ι,
      weight X (delta w) = 0 → weight Z (delta w) ≠ 0 := by
  classical
  obtain ⟨v, hv, hr⟩ := hr
  have hc : ∃ u, det u v ≠ 0 := by
    by_cases h : v.2 = 0
    · exact ⟨(0,1), by simpa [det] using (show v.1 ≠ 0 from fun e => hv (Prod.ext e h))⟩
    exact ⟨(1,0), by simpa [det] using h⟩
  obtain ⟨u, hd⟩ := hc
  choose p' hp' hpp using fun g => transform_row hd (hp g)
  choose q' hq' hqq using fun g => transform_row hd (hq g)
  have hs (d) (h : OnBase X s d) :
      ∃ r : ℚ, weight (frame u v ∘ Y) d 1 = (r : K) := by
    rw [reweight]
    exact hr d h
  obtain ⟨Y', hy, he⟩ := correct_second hs
  have hcover (a : Supports X) : Reads (OnBase X a.val) Y' (p' (group a)) ∨
      Reads (OnBase X a.val) Y' (q' (group a)) := by
    rcases cover a with h | h
    · exact .inl ((h.transform (hpp _)).congr he)
    · exact .inr ((h.transform (hqq _)).congr he)
  obtain ⟨Z, _, hz⟩ := grouped ((adm.frame hd).congr he) group p' q' hp' hq' hcover
    (fun a b hab i hi hj => hy i (overlap a b hab i hi hj))
  exact ⟨Z, hz⟩



/-- No bound on the number of maximal supports or directions. If the
cross-group intersections are all contained in one active support,
admissibility alone supplies the reading on their union. -/
theorem six_active_cut {G : Type*} {n : ℕ} {X : Fin n → Fin 4 → ℚ} {Y : Fin n → Fin 2 → K}
    (adm : Admissible X Y) (group : Supports X → G)
    (p q : G → Row K) (hp : ∀ g, p g ≠ 0) (hq : ∀ g, q g ≠ 0)
    (cover : ∀ a : Supports X, Reads (OnBase X a.val) Y (p (group a)) ∨
      Reads (OnBase X a.val) Y (q (group a)))
    {s : Finset (Fin n)} (hs : Active X s)
    (overlap : ∀ a b : Supports X, group a ≠ group b → a.val ∩ b.val ⊆ s) :
    n ≤ L 6 := by
  obtain ⟨_, hz⟩ := cut adm.localTest group p q hp hq cover
    (fun a b h _ hi hj => overlap a b h (Finset.mem_inter.mpr ⟨hi,hj⟩))
    (hs.hasReading adm.localTest)
  exact bound_pair hz

/-- Each group can instead be given by two active parent sets. The
directions themselves are then unnecessary as input data. -/
theorem six_paired_cover {G : Type*} {n : ℕ} {X : Fin n → Fin 4 → ℚ} {Y : Fin n → Fin 2 → K}
    (adm : Admissible X Y) (A B : G → Supports X)
    (cover : ∀ a : Supports X, ∃ g, a.val ⊆ (A g).val ∨ a.val ⊆ (B g).val)
    {s : Finset (Fin n)} (hr : HasReading X Y s)
    (overlap : ∀ g h, g ≠ h →
      ((A g).val ∪ (B g).val) ∩ ((A h).val ∪ (B h).val) ⊆ s) : n ≤ L 6 := by
  classical
  choose group h using cover
  choose p hp h₁ using fun g => (A g).property.reads adm.localTest
  choose q hq h₂ using fun g => (B g).property.reads adm.localTest
  have hcover (a : Supports X) : Reads (OnBase X a.val) Y (p (group a)) ∨
      Reads (OnBase X a.val) Y (q (group a)) := by
    rcases h a with ha | ha
    · exact .inl ((h₁ _).mono fun _ he => he.mono ha)
    · exact .inr ((h₂ _).mono fun _ he => he.mono ha)
  have mem (a : Supports X) : a.val ⊆ (A (group a)).val ∪ (B (group a)).val := by
    rcases h a with ha | ha
    · exact ha.trans Finset.subset_union_left
    · exact ha.trans Finset.subset_union_right
  obtain ⟨_, hz⟩ := cut adm.localTest group p q hp hq hcover
    (fun a b hab _ hi hj => overlap _ _ hab (Finset.mem_inter.mpr ⟨mem a hi,mem b hj⟩)) hr
  exact bound_pair hz

/-- In particular the common part may be covered by a single active
support, with no separate linear assumptions on the heights. -/
theorem six_active_cover {G : Type*} {n : ℕ} {X : Fin n → Fin 4 → ℚ} {Y : Fin n → Fin 2 → K}
    (adm : Admissible X Y) (A B : G → Supports X)
    (cover : ∀ a : Supports X, ∃ g, a.val ⊆ (A g).val ∨ a.val ⊆ (B g).val)
    {s : Finset (Fin n)} (hs : Active X s)
    (overlap : ∀ g h, g ≠ h →
      ((A g).val ∪ (B g).val) ∩ ((A h).val ∪ (B h).val) ⊆ s) : n ≤ L 6 :=
  six_paired_cover adm A B cover (hs.hasReading adm.localTest) overlap


end Zakharov.Six
