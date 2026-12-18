import TetraStereo.Combinatorics.ZakharovSixFrame

/-!
# Three arbitrary primary directions, including coincident directions

In dimension six, four rational coordinates plus at most three active
supports covering all comparisons suffice. No restriction on intersection
sizes or on the degree of the coefficient field is needed.
-/

noncomputable section
namespace Zakharov.Six
variable {K : Type*} [Field K] [CharZero K]

def Aligned (u v g : Row K) : Prop :=
  ∃ (a b : ℚ) (t : K), (a ≠ 0 ∨ b ≠ 0) ∧ t ≠ 0 ∧
    ∀ x, a • read u x + b • read v x = t * read g x

omit [CharZero K] in
theorem parallel {p q : Row K} (hp : p ≠ 0) (hq : q ≠ 0) (h : det p q = 0) :
    ∃ t : K, t ≠ 0 ∧ ∀ x, read p x = t * read q x := by
  unfold det at h
  by_cases h1 : q.1 = 0
  · have h2 : q.2 ≠ 0 := fun e => hq (Prod.ext h1 e)
    rw [h1, mul_zero, sub_zero] at h
    have p1 := (mul_eq_zero.mp h).resolve_right h2
    have p2 : p.2 ≠ 0 := fun e => hp (Prod.ext p1 e)
    refine ⟨p.2 / q.2, div_ne_zero p2 h2, fun x => ?_⟩
    simp [read, h1, p1, ← mul_assoc, div_mul_cancel₀ _ h2]
  · have p1 : p.1 ≠ 0 := by
      intro e
      rw [e, zero_mul, zero_sub, neg_eq_zero] at h
      exact hp (Prod.ext e ((mul_eq_zero.mp h).resolve_right h1))
    refine ⟨p.1 / q.1, div_ne_zero p1 h1, fun x => ?_⟩
    unfold read
    field_simp
    linear_combination -x 1 * h

theorem Aligned.parallel {u v p q : Row K} (ha : Aligned u v p)
    (hp : p ≠ 0) (hq : q ≠ 0) (h : det p q = 0) : Aligned u v q := by
  obtain ⟨s, hs, eq⟩ := Zakharov.Six.parallel hp hq h
  obtain ⟨a, b, t, ab, ht, h⟩ := ha
  exact ⟨a, b, t*s, ab, mul_ne_zero ht hs, fun x => by rw [h, eq, mul_assoc]⟩

theorem aligned_left (u v : Row K) : Aligned u v u :=
  ⟨1, 0, 1, .inl one_ne_zero, one_ne_zero, fun _ => by simp⟩

theorem aligned_right (u v : Row K) : Aligned u v v :=
  ⟨0, 1, 1, .inr one_ne_zero, one_ne_zero, fun _ => by simp⟩


theorem frame_pair {p q r : Row K} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (pq : det p q ≠ 0) :
    ∃ u v : Row K, det u v ≠ 0 ∧ Aligned u v p ∧ Aligned u v q ∧ Aligned u v r := by
  by_cases pr : det p r = 0
  · exact ⟨p, q, pq, aligned_left _ _, aligned_right _ _,
      (aligned_left p q).parallel hp hr pr⟩
  by_cases qr : det q r = 0
  · exact ⟨p, q, pq, aligned_left _ _, aligned_right _ _,
      (aligned_right p q).parallel hq hr qr⟩
  let u : Row K := (-det q r * p.1, -det q r * p.2)
  let v : Row K := (det p r * q.1, det p r * q.2)
  refine ⟨u, v, ?_, ?_, ?_, ?_⟩
  · rw [show det u v = -det q r * det p r * det p q by simp [u, v, det]; ring]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr qr) pr) pq
  · exact ⟨1, 0, -det q r, .inl one_ne_zero, neg_ne_zero.mpr qr,
      fun x => by simp [u, read]; ring⟩
  · exact ⟨0, 1, det p r, .inr one_ne_zero, pr, fun x => by simp [v, read]; ring⟩
  · exact ⟨1, 1, det p q, .inl one_ne_zero, pq, fun x => by simp [u, v, read, det]; ring⟩

theorem frame_three {p q r : Row K} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
    ∃ u v : Row K, det u v ≠ 0 ∧ Aligned u v p ∧ Aligned u v q ∧ Aligned u v r := by
  by_cases pq : det p q = 0
  · by_cases pr : det p r = 0
    · have hc : ∃ v, det p v ≠ 0 := by
        by_cases h : p.1 = 0
        · exact ⟨(1, 0), by simpa [det] using (show p.2 ≠ 0 from fun e => hp (Prod.ext h e))⟩
        · exact ⟨(0, 1), by simpa [det] using h⟩
      obtain ⟨v, hv⟩ := hc
      exact ⟨p, v, hv, aligned_left _ _, (aligned_left p v).parallel hp hq pq,
        (aligned_left p v).parallel hp hr pr⟩
    obtain ⟨u, v, hd, h₁, h₂, h₃⟩ := frame_pair hp hr hq pr
    exact ⟨u, v, hd, h₁, h₃, h₂⟩
  exact frame_pair hp hq hr pq



variable {ι P : Type} [Fintype ι] {X : ι → P → ℚ} {Y : ι → Fin 2 → K}

/-- The scale of a direction may vary between supports. -/
def Reads (R : (ι → ℚ) → Prop) (Y : ι → Fin 2 → K) (p : Row K) : Prop :=
  ∃ c : K, c ≠ 0 ∧ ∀ e, R e → ∃ q : ℚ, read p (weight Y e) = q • c

theorem Reads.mono {R S : (ι → ℚ) → Prop} {p : Row K}
    (h : Reads R Y p) (hs : ∀ d, S d → R d) : Reads S Y p := by
  obtain ⟨c, hc, he⟩ := h
  exact ⟨c, hc, fun e h => he e (hs e h)⟩

theorem Reads.primary {R : (ι → ℚ) → Prop} {u v p : Row K}
    (hr : Reads R Y p) (ha : Aligned u v p) : Primary R (frame u v ∘ Y) := by
  obtain ⟨a, b, t, ab, ht, he⟩ := ha
  obtain ⟨c, hc, hh⟩ := hr
  refine ⟨a, b, t*c, ab, mul_ne_zero ht hc, fun d hd => ?_⟩
  obtain ⟨q, hq⟩ := hh d hd
  refine ⟨q, ?_⟩
  rw [reweight]
  change a • read u (weight Y d) + b • read v (weight Y d) = _
  rw [he, hq, mul_smul_comm]

omit [CharZero K] in
theorem dual_read (g : Module.Dual K (Fin 2 → K)) :
    ∃ p : Row K, ∀ x, g x = read p x := by
  let a : Fin 2 → K := ![1, 0]
  let b : Fin 2 → K := ![0, 1]
  refine ⟨(g a, g b), fun x => ?_⟩
  have hh : x 0 • a + x 1 • b = x := by
    ext i
    fin_cases i <;> simp [a, b]
  calc
    g x = g (x 0 • a + x 1 • b) := by rw [hh]
    _ = _ := by simp [map_smul, read, mul_comm]

theorem Active.reads {s : Finset ι} (hs : Active X s) (adm : Local X Y) :
    ∃ p : Row K, p ≠ 0 ∧ Reads (OnBase X s) Y p := by
  obtain ⟨w, rfl, hw⟩ := hs
  obtain ⟨g, hg, hn⟩ := adm w hw
  obtain ⟨p, hp⟩ := dual_read g
  refine ⟨p, ?_, 1, one_ne_zero, fun d hd => ?_⟩
  · intro he
    apply hn
    simp [hp, he, read]
  · obtain ⟨q, hq⟩ := hg d hd
    exact ⟨q, by rw [← hp, hq, Rat.smul_def, mul_one]⟩

theorem three_cover {p q r : Row K} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (cover : ∀ s, Active X s → Reads (OnBase X s) Y p ∨
      Reads (OnBase X s) Y q ∨ Reads (OnBase X s) Y r) :
    ∃ u v : Row K, det u v ≠ 0 ∧
      ∀ s, Active X s → ∃ t, s ⊆ t ∧ Primary (OnBase X t) (frame u v ∘ Y) := by
  obtain ⟨u, v, hd, h₁, h₂, h₃⟩ := frame_three hp hq hr
  refine ⟨u, v, hd, fun s hs => ⟨s, Finset.Subset.refl _, ?_⟩⟩
  rcases cover s hs with h | h | h
  · exact h.primary h₁
  · exact h.primary h₂
  · exact h.primary h₃

/-- Three arbitrary directions suffice, even if they occur on arbitrarily
many active supports. Repetitions of directions are allowed. -/
theorem six_three_directions {n : ℕ} {X : Fin n → Fin 4 → ℚ} {Y : Fin n → Fin 2 → K}
    (adm : Admissible X Y) {p q r : Row K} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (cover : ∀ s, Active X s → Reads (OnBase X s) Y p ∨
      Reads (OnBase X s) Y q ∨ Reads (OnBase X s) Y r) : n ≤ L 6 := by
  obtain ⟨_, _, hd, hc⟩ := three_cover hp hq hr cover
  exact six_frame hd adm hc



/-- Activity supplies a direction on each member of the cover.
Taking the same set twice permits covers of sizes one and two. -/
theorem six_three_sets {n : ℕ} {X : Fin n → Fin 4 → ℚ} {Y : Fin n → Fin 2 → K}
    (adm : Admissible X Y) {A B C : Finset (Fin n)}
    (ha : Active X A) (hb : Active X B) (hc : Active X C)
    (cover : ∀ s, Active X s → s ⊆ A ∨ s ⊆ B ∨ s ⊆ C) : n ≤ L 6 := by
  obtain ⟨p, hp, h₁⟩ := ha.reads adm.localTest
  obtain ⟨q, hq, h₂⟩ := hb.reads adm.localTest
  obtain ⟨r, hr, h₃⟩ := hc.reads adm.localTest
  apply six_three_directions adm hp hq hr
  intro s hs
  rcases cover s hs with h | h | h
  · exact .inl (h₁.mono fun _ he => he.mono h)
  · exact .inr (.inl (h₂.mono fun _ he => he.mono h))
  · exact .inr (.inr (h₃.mono fun _ he => he.mono h))


end Zakharov.Six
