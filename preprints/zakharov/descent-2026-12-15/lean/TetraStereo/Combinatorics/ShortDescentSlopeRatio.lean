import TetraStereo.Combinatorics.ShortDescentSlope

/-!
# The exact cross-ratio test in two residual variables

An arbitrary finite family of coefficient vectors in two variables can
be made prime-valued up to individual scalars precisely when all defined
cross-ratios lie in the prime field. Zero vectors and repeated directions
are allowed. The ambient generators need not be independent.
-/
namespace Zakharov.Transport

variable {K : Type} [Field K]

def wedge (x y : Fin 2 → K) := x 0 * y 1 - x 1 * y 0

private theorem wedge_expand (x y u : Fin 2 → K) (j : Fin 2) :
    wedge x y * u j = wedge u y * x j + wedge x u * y j := by
  fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, wedge] <;> ring

private theorem wedge_partner {x : Fin 2 → K} (hx : x ≠ 0) :
    ∃ y : Fin 2 → K, wedge x y ≠ 0 := by
  by_cases h0 : x 0 = 0
  · have h1 : x 1 ≠ 0 := by
      intro h
      apply hx
      funext i
      fin_cases i <;> simp [h0,h]
    exact ⟨![1,0], by simp [wedge,h1]⟩
  · exact ⟨![0,1], by simp [wedge,h0]⟩

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

/-- A division-free condition, with the two denominator factors required nonzero. -/
def PrimeRatios (D : Finset (Fin 2 → K)) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, ∀ u ∈ D, wedge x z ≠ 0 → wedge u y ≠ 0 →
    ∃ r : ZMod p, wedge x u * wedge z y = algebraMap (ZMod p) K r * (wedge x z * wedge u y)

private def Represented (U : Fin 2 → Fin 2 → K) (u : Fin 2 → K) : Prop :=
  ∃ a : K, a ≠ 0 ∧ ∃ b : Fin 2 → ZMod p, ∀ j,
    u j = a * ∑ i, algebraMap (ZMod p) K (b i) * U i j

private theorem represented_zero (U : Fin 2 → Fin 2 → K) : Represented p U 0 :=
  ⟨1,one_ne_zero,0, by simp⟩

private theorem represented_frame (x y u : Fin 2 → K) (hd : wedge x y ≠ 0)
    (l m : K) (hl : l ≠ 0) (hm : m ≠ 0)
    (hr : wedge u y ≠ 0 → ∃ r : ZMod p,
      wedge x u * l = algebraMap (ZMod p) K r * (m * wedge u y)) :
    Represented p ![l • x, m • y] u := by
  by_cases hu : u = 0
  · rw [hu]
    exact represented_zero p _
  by_cases hy : wedge u y = 0
  · have hx : wedge x u ≠ 0 := by
      intro h
      apply hu
      funext j
      exact (mul_eq_zero.mp (by simpa [hy,h] using wedge_expand x y u j :
        wedge x y * u j = 0)).resolve_left hd
    refine ⟨wedge x u / (wedge x y * m), div_ne_zero hx (mul_ne_zero hd hm),
      ![0,1], fun j => ?_⟩
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero,
      map_one, zero_mul, zero_add, one_mul, Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hd hm)]
    linear_combination m * wedge_expand x y u j + (m * x j) * hy
  · obtain ⟨r,hr⟩ := hr hy
    refine ⟨wedge u y / (wedge x y * l), div_ne_zero hy (mul_ne_zero hd hl),
      ![1,r], fun j => ?_⟩
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_one,
      one_mul, Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hd hl)]
    linear_combination l * wedge_expand x y u j + y j * hr

private theorem wedge_scaled (x y : Fin 2 → K) (l m : K) (hd : wedge x y ≠ 0)
    (hl : l ≠ 0) (hm : m ≠ 0) : wedge (l • x) (m • y) ≠ 0 := by
  have e : wedge (l • x) (m • y) = (l * m) * wedge x y := by
    simp only [wedge, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  exact mul_ne_zero (mul_ne_zero hl hm) hd

private theorem represented_axial (D : Finset (Fin 2 → K)) (x y : Fin 2 → K)
    (hd : wedge x y ≠ 0)
    (ha : ∀ u ∈ D, wedge u y ≠ 0 → wedge x u = 0) :
    ∃ U : Fin 2 → Fin 2 → K, wedge (U 0) (U 1) ≠ 0 ∧ ∀ u ∈ D, Represented p U u := by
  refine ⟨![(1 : K) • x, (1 : K) • y], wedge_scaled x y 1 1 hd one_ne_zero one_ne_zero,
    fun u hu => ?_⟩
  exact represented_frame p x y u hd 1 1 one_ne_zero one_ne_zero
    (fun hy => ⟨0, by simp [ha u hu hy]⟩)

private theorem represented_of_ratios (D : Finset (Fin 2 → K)) (h : PrimeRatios p D) :
    ∃ U : Fin 2 → Fin 2 → K, wedge (U 0) (U 1) ≠ 0 ∧ ∀ u ∈ D, Represented p U u := by
  by_cases h0 : ∃ x ∈ D, x ≠ 0
  · obtain ⟨x,hx,hx'⟩ := h0
    by_cases h1 : ∃ y ∈ D, wedge x y ≠ 0
    · obtain ⟨y,hy,hd⟩ := h1
      by_cases h2 : ∃ z ∈ D, wedge x z ≠ 0 ∧ wedge z y ≠ 0
      · obtain ⟨z,hz,hm,hl⟩ := h2
        exact ⟨![wedge z y • x, wedge x z • y], wedge_scaled x y _ _ hd hl hm,
          fun u hu =>
          represented_frame p x y u hd _ _ hl hm (h x hx y hy z hz u hu hm)⟩
      · exact represented_axial p D x y hd
          (fun u hu hy' => by_contradiction fun hx' => h2 ⟨u,hu,hx',hy'⟩)
    · obtain ⟨y,hd⟩ := wedge_partner hx'
      exact represented_axial p D x y hd (fun u hu _ => by_contradiction fun h => h1 ⟨u,hu,h⟩)
  · push Not at h0
    exact ⟨![![1,0],![0,1]], by simp [wedge],
      fun u hu => by rw [h0 u hu]; exact represented_zero p _⟩

theorem invertible_of_ratios (D : Finset (Fin 2 → K)) (h : PrimeRatios p D) :
    ∃ U : Fin 2 → Fin 2 → K, wedge (U 0) (U 1) ≠ 0 ∧ ∀ u ∈ D, ∃ a : K, a ≠ 0 ∧
      ∃ b : Fin 2 → ZMod p, ∀ j, u j = a * ∑ i, algebraMap (ZMod p) K (b i) * U i j :=
  represented_of_ratios p D h

private theorem wedge_map (U : Fin 2 → Fin 2 → K) (x y : Fin 2 → K)
    (a b : K) (s t : Fin 2 → ZMod p)
    (hx : ∀ j, x j = a * ∑ i, algebraMap (ZMod p) K (s i) * U i j)
    (hy : ∀ j, y j = b * ∑ i, algebraMap (ZMod p) K (t i) * U i j) :
    wedge x y = a * b * wedge (U 0) (U 1) * algebraMap (ZMod p) K (wedge s t) := by
  simp only [wedge,hx,hy,Fin.sum_univ_two,map_sub,map_mul]
  ring

private theorem ratios_of_represented (D : Finset (Fin 2 → K)) (U : Fin 2 → Fin 2 → K)
    (h : ∀ u ∈ D, Represented p U u) : PrimeRatios p D := by
  intro x hx y hy z hz u hu hxz huy
  obtain ⟨a,_,s,hs⟩ := h x hx
  obtain ⟨b,_,t,ht⟩ := h y hy
  obtain ⟨c,_,v,hv⟩ := h z hz
  obtain ⟨d,_,w,hw⟩ := h u hu
  let A := a * b * c * d * (wedge (U 0) (U 1))^2
  let n := wedge s w * wedge v t
  let m := wedge s v * wedge w t
  have hn : wedge x u * wedge z y = A * algebraMap (ZMod p) K n := by
    rw [wedge_map p U x u a d s w hs hw, wedge_map p U z y c b v t hv ht]
    simp only [A,n,map_mul]
    ring
  have hm : wedge x z * wedge u y = A * algebraMap (ZMod p) K m := by
    rw [wedge_map p U x z a c s v hs hv, wedge_map p U u y d b w t hw ht]
    simp only [A,m,map_mul]
    ring
  have hne := mul_ne_zero hxz huy
  rw [hm] at hne
  refine ⟨n / m, ?_⟩
  rw [hn,hm,map_div₀,mul_left_comm (_ / _) A,
    div_mul_cancel₀ _ (right_ne_zero_of_mul hne)]

theorem cross_ratio_iff (D : Finset (Fin 2 → K)) :
    (∃ U : Fin 2 → Fin 2 → K, ∀ u ∈ D, ∃ a : K, a ≠ 0 ∧
      ∃ b : Fin 2 → ZMod p, ∀ j, u j = a * ∑ i, algebraMap (ZMod p) K (b i) * U i j) ↔
    PrimeRatios p D :=
  ⟨fun ⟨U,h⟩ => ratios_of_represented p D U h, fun h => by
    obtain ⟨U,_,hu⟩ := invertible_of_ratios p D h
    exact ⟨U,hu⟩⟩

/-- The ratios 0 and 1 account for all collisions with nonzero denominator. -/
theorem distinct_of_bad_ratio {x y z u : Fin 2 → K}
    (_hxz : wedge x z ≠ 0) (_huy : wedge u y ≠ 0)
    (h : ¬∃ r : ZMod p, wedge x u * wedge z y =
      algebraMap (ZMod p) K r * (wedge x z * wedge u y)) :
    wedge x y ≠ 0 ∧ wedge x u ≠ 0 ∧ wedge z y ≠ 0 ∧ wedge z u ≠ 0 := by
  have h0 : wedge x u * wedge z y ≠ 0 := fun e => h ⟨0, by simpa using e⟩
  have h1 : wedge x y * wedge z u ≠ 0 := by
    intro e
    apply h
    refine ⟨1, ?_⟩
    rw [map_one,one_mul]
    unfold wedge at *
    linear_combination e
  exact ⟨left_ne_zero_of_mul h1, left_ne_zero_of_mul h0, right_ne_zero_of_mul h0,
    right_ne_zero_of_mul h1⟩

assert_kernel_only invertible_of_ratios
assert_kernel_only distinct_of_bad_ratio

assert_kernel_only cross_ratio_iff
#print axioms Zakharov.Transport.cross_ratio_iff
end Zakharov.Transport
