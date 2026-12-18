import TetraStereo.Combinatorics.ZakharovSixInteractions

/-!
# Irrational ratios forced by the cancellation test

A rational-valued reading gives a rational coordinate on a space of
cancelling height vectors. If the remaining line has rational dimension
at most one, the whole space has rational coordinates in a field basis.
This turns the obstruction into a pair of actual linear dependencies.
-/

noncomputable section
namespace Zakharov.Six

variable {K : Type} [Field K] [CharZero K]

private theorem lift_unit (W : Submodule ℚ (Fin 2 → K))
    (f : Module.Dual K (Fin 2 → K)) (hf : f ≠ 0)
    (hr : ∀ x ∈ W, ∃ q : ℚ, f x = (q : K)) :
    ∃ u, f u = 1 ∧ ∀ x ∈ W, x - f x • u ∈ W := by
  by_cases h : ∃ y ∈ W, f y ≠ 0
  · obtain ⟨y, hy, ne⟩ := h
    obtain ⟨q,hq⟩ := hr y hy
    refine ⟨(f y)⁻¹ • y, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ ne], fun x hx => ?_⟩
    obtain ⟨r,hxr⟩ := hr x hx
    apply W.sub_mem hx
    rw [hxr, hq, ← Rat.cast_inv, Rat.cast_smul_eq_qsmul, Rat.cast_smul_eq_qsmul]
    exact W.smul_mem _ (W.smul_mem _ hy)
  push_neg at h
  obtain ⟨y,hy⟩ : ∃ y, f y ≠ 0 := by
    by_contra! he
    exact hf (LinearMap.ext he)
  exact ⟨(f y)⁻¹ • y, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hy],
    fun x hx => by simpa only [h x hx, zero_smul, sub_zero] using hx⟩

/-- Failure of rational coordinates is witnessed inside one field line
by two vectors whose ratio lies outside the rationals. -/
theorem irrational_kernel (W : Submodule ℚ (Fin 2 → K))
    (p : Row K) (hp : p ≠ 0) (hr : ∀ x ∈ W, ∃ q : ℚ, read p x = (q : K))
    (bad : ¬ ∃ a b : Row K, det a b ≠ 0 ∧ ∀ x ∈ W, RationalIn a b x) :
    ∃ x ∈ W, x ≠ 0 ∧ read p x = 0 ∧
      ∃ t : K, (∀ q : ℚ, t ≠ (q : K)) ∧ t • x ∈ W := by
  let f : Module.Dual K (Fin 2 → K) := (LinearMap.proj 0).comp (frame p p)
  have hf : f ≠ 0 := by
    intro he
    apply hp
    have h (x) : read p x = 0 := LinearMap.congr_fun he x
    exact Prod.ext (by simpa [read] using h ![1,0]) (by simpa [read] using h ![0,1])
  obtain ⟨u, hu, hs⟩ := lift_unit W f hf hr
  have hp' : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
    by_contra! h
    exact hp (Prod.ext h.1 h.2)
  by_contra! no
  have line : ∃ v, v ≠ 0 ∧ f v = 0 ∧
      ∀ x ∈ W, f x = 0 → ∃ q : ℚ, x = (q : K) • v := by
    by_cases h : ∃ v ∈ W, v ≠ 0 ∧ f v = 0
    · obtain ⟨v,hv,nv,fv⟩ := h
      refine ⟨v,nv,fv,fun x hx fx => ?_⟩
      obtain ⟨t,ht⟩ := line_two (v := v) (w := x) hp' fv fx nv
      have he : ∃ q : ℚ, t = (q : K) := by
        by_contra! hn
        exact no v hv nv fv t hn (ht ▸ hx)
      obtain ⟨q,rfl⟩ := he
      exact ⟨q,ht⟩
    push_neg at h
    refine ⟨![p.2,-p.1], ?_, ?_, fun x hx fx => ⟨0, ?_⟩⟩
    · intro hz
      have h0 := congrFun hz 0
      have h1 := congrFun hz 1
      simp at h0 h1
      exact hp (Prod.ext h1 h0)
    · change read p _ = _
      simp [read, mul_comm]
    · rw [Rat.cast_zero, zero_smul]
      exact by_contra fun ne => h x hx ne fx
  obtain ⟨v,nv,fv,sp⟩ := line
  have nu : u ≠ 0 := fun he => one_ne_zero (by rw [← hu, he, map_zero])
  apply bad
  refine ⟨(u 0,v 0), (u 1,v 1), ?_, fun x hx => ?_⟩
  · intro hd
    have eq : u 1 * v 0 + -u 0 * v 1 = 0 := by
      change u 0 * v 1 - v 0 * u 1 = 0 at hd
      linear_combination -hd
    have ne : u 1 ≠ 0 ∨ -u 0 ≠ 0 := by
      by_contra! h
      apply nu
      ext j
      fin_cases j <;> simp [h.1, neg_eq_zero.mp h.2]
    obtain ⟨t, ht⟩ := line_two (v := u) (w := v) ne (by ring) eq nu
    rw [ht, map_smul, hu, smul_eq_mul, mul_one] at fv
    exact nv (by rw [ht, fv, zero_smul])
  · obtain ⟨q,hq⟩ := hr x hx
    obtain ⟨r,he⟩ := sp _ (hs x hx) (by rw [map_sub, map_smul, hu, smul_eq_mul, mul_one, sub_self])
    change f x = (q : K) at hq
    rw [hq, sub_eq_iff_eq_add] at he
    refine ⟨![q,r], ?_⟩
    rw [he]
    ext j
    fin_cases j <;> simp [frame, read] <;> ring


variable {G : Type} [Fintype G] {n : ℕ} {X : Fin n → Fin 4 → ℚ}
  {Y : Fin n → Fin 2 → K}

def cancellations (Y : Fin n → Fin 2 → K) (V : G → Submodule ℚ (Fin n → ℚ))
    (g : G) : Submodule ℚ (Fin 2 → K) where
  carrier := {x | ∃ z : ∀ i, V i, (∑ i, (z i).val) = 0 ∧ weight Y (z g).val = x}
  zero_mem' := ⟨0, by simp, by simp [weight_eq_sum]⟩
  add_mem' := by
    rintro _ _ ⟨z,hz,rfl⟩ ⟨w,hw,rfl⟩
    refine ⟨z+w, ?_, ?_⟩
    · simp [Finset.sum_add_distrib, hz, hw]
    · simp [weight, add_smul, Finset.sum_add_distrib, funext_iff]
  smul_mem' := by
    rintro a _ ⟨z,hz,rfl⟩
    refine ⟨a • z, ?_, ?_⟩
    · simp [← Finset.smul_sum, hz]
    · simp [weight, mul_smul, Finset.smul_sum, funext_iff]

/-- A single nonzero covector reads all comparisons assigned to this
group, after a choice of normalization common to that group. -/
def GroupRow (X : Fin n → Fin 4 → ℚ) (Y : Fin n → Fin 2 → K)
    (group : Supports X → G) (g : G) (p : Row K) : Prop :=
  p ≠ 0 ∧ ∀ s : Supports X, group s = g → ∀ d, OnBase X s.val d →
    ∃ q : ℚ, read p (weight Y d) = (q : K)

omit [Fintype G] in
theorem GroupRow.on_span {group : Supports X → G} {g : G} {p : Row K}
    (hr : GroupRow X Y group g p) (d : Fin n → ℚ) (hd : d ∈ differences X group g) :
    ∃ q : ℚ, read p (weight Y d) = (q : K) := by
  let f := (((LinearMap.proj 0).comp (frame p p)).restrictScalars ℚ).comp (combine Y)
  have he (e) : f e = read p (weight Y e) := by rw [weight_eq_sum]; rfl
  rw [← he]
  induction hd using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,hw,hg,rfl⟩ := hx
    rw [he]
    exact hr.2 _ hg _ (delta_base w X hw)
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ ih jh =>
    obtain ⟨q,hq⟩ := ih
    obtain ⟨r,hr⟩ := jh
    exact ⟨q+r, by rw [map_add, hq, hr, Rat.cast_add]⟩
  | smul a x _ ih =>
    obtain ⟨q,hq⟩ := ih
    exact ⟨a*q, by rw [map_smul, hq, Rat.smul_def, Rat.cast_mul]⟩

omit [Fintype G] in
theorem GroupRow.reads {group : Supports X → G} {g : G} {p : Row K}
    (hr : GroupRow X Y group g p) (s : Supports X) (hs : group s = g) :
    Reads (OnBase X s.val) Y p := by
  refine ⟨1, one_ne_zero, fun e he => ?_⟩
  obtain ⟨q,hq⟩ := hr.2 s hs e he
  exact ⟨q, by rw [hq, Rat.smul_def, mul_one]⟩

/-- For every frame there is a direction outside its rational slopes
and an irrational pair in that direction's kernel. Both members of the
pair arise from inter-group cancellations of actual comparison differences. -/
theorem irrational_overlap (hn : L 6 < n) (adm : Admissible X Y)
    (group : Supports X → G) (p : G → Row K)
    (hr : ∀ g, GroupRow X Y group g (p g))
    {u v : Row K} (hd : det u v ≠ 0) :
    ∃ g, ¬ Aligned u v (p g) ∧
      ∃ x ∈ cancellations Y (differences X group) g, x ≠ 0 ∧ read (p g) x = 0 ∧
        ∃ t : K, (∀ q : ℚ, t ≠ (q : K)) ∧ t • x ∈ cancellations Y (differences X group) g := by
  let V := differences X group
  have ex : ∃ g, ¬ Aligned u v (p g) ∧ ¬ Boundary Y V g := by
    by_contra! no
    apply hn.not_ge
    apply six_boundary adm V group (fun w hw => Submodule.subset_span ⟨w, hw, rfl, rfl⟩) hd
    intro g
    by_cases h : Aligned u v (p g)
    · exact .inr fun s hs => ((hr g).reads s hs).primary h
    have ne := (hr g).1
    exact .inl ⟨⟨p g,p g,p g,ne,ne,ne,fun s hs => .inl ((hr g).reads s hs)⟩,no g h⟩
  obtain ⟨g,hg,bad⟩ := ex
  refine ⟨g, hg, irrational_kernel _ _ (hr g).1 ?_ ?_⟩
  · rintro _ ⟨z, _, rfl⟩
    exact (hr g).on_span _ (z g).property
  · rintro ⟨a,b,hab,he⟩
    exact bad ⟨a,b,hab,fun z hz => he _ ⟨z,hz,rfl⟩⟩

open scoped Classical in
/-- A non-vacuous grouping. One can always take one group per active
support, with the rational reading supplied by admissibility. -/
theorem irrational_support (hn : L 6 < n) (adm : Admissible X Y)
    {u v : Row K} (hd : det u v ≠ 0) :
    ∃ (s : Supports X) (p : Row K), GroupRow X Y id s p ∧ ¬ Aligned u v p ∧
      ∃ (x : Fin 2 → K) (t : K), x ≠ 0 ∧ read p x = 0 ∧ (∀ q : ℚ, t ≠ (q : K)) ∧
        ∀ y ∈ ({x, t • x} : Set (Fin 2 → K)),
          ∃ z : ∀ i, differences X id i,
            (∑ i, (z i).val) = 0 ∧ weight Y (z s).val = y := by
  classical
  choose p hp hr using fun s : Supports X => s.property.hasReading adm.localTest
  have H (s : Supports X) : GroupRow X Y id s (p s) := by
    refine ⟨hp s, fun i hi => ?_⟩
    change i = s at hi
    subst i
    exact hr s
  obtain ⟨s,hs,x,hx,hnx,hzero,t,ht,hxt⟩ := irrational_overlap hn adm id p H hd
  refine ⟨s,p s,H s,hs,x,t,hnx,hzero,ht,fun y hy => ?_⟩
  rcases hy with e | e
  · rw [e]
    exact hx
  · rw [Set.mem_singleton_iff] at e
    rw [e]
    exact hxt

end Zakharov.Six
