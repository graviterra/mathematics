import TetraStereo.Combinatorics.WideBasis

/-!
# The maximal bounded image is a hollow integral configuration

This version uses all strictly positive real barycentric weights. A
failure in dimension d+1 has at most d−1 bounded coordinates. If that
image is a segment, the failure already occurs one dimension lower.
-/
namespace Zakharov.Family
open Filter Finset Phase
open scoped Classical
variable {d n k : ℕ}

theorem nonintegral (f : Family d n) [Nontrivial (Fin n)]
    (θ : Fin n → ℝ) (ht : ∀ i, 0 < θ i) (total : ∑ i, θ i = 1) :
    ∃ r : Row (Fin n), f.Global r ∧ ∀ z : ℤ, ∑ i, θ i * (r i : ℝ) ≠ z := by
  obtain ⟨L,hL⟩ := finite_box ht total
  have pick : ∀ᶠ j in (u : Filter ℕ), ∃ a b : Fin n → Fin (L+1),
      NullRow (f.X j) (diff a b) ∧
      Complex.exp (2 * Real.pi * Complex.I * ∑ i, (θ i : ℂ) * (diff a b i : ℂ)) ≠ 1 := by
    refine Eventually.of_forall fun j => ?_
    letI : NeZero (f.p j) := ⟨(f.prime j).ne_zero⟩
    exact hL (f.hollow j)
  obtain ⟨a,ha⟩ := Ultrafilter.eventually_exists_iff.mp pick
  obtain ⟨b,hb⟩ := Ultrafilter.eventually_exists_iff.mp ha
  let r := diff a b
  refine ⟨r, (f.affine _ _).mpr ?_,?_⟩
  · refine hb.mono fun j hj => ?_
    letI : Fact (f.p j).Prime := ⟨f.prime j⟩
    obtain ⟨c,v,he⟩ := (nullRow_iff_affine _ _).mp hj.1
    exact ⟨c,v,fun i _ => he i⟩
  · intro z hz
    have cast : (∑ i, (θ i : ℂ) * (r i : ℂ)) = z := by exact_mod_cast hz
    obtain ⟨_,_,bad⟩ := hb.exists
    apply bad
    change Complex.exp (2 * Real.pi * Complex.I * ∑ i, (θ i : ℂ) * (r i : ℂ)) = 1
    rw [cast,Complex.exp_eq_one_iff]
    exact ⟨z,mul_comm _ _⟩

def HollowImage (b : Fin k → Row (Fin n)) :=
  ∀ θ : Fin n → ℝ, (∀ i, 0 < θ i) → ∑ i, θ i = 1 →
    ∀ z : Fin k → ℤ, (∀ l, ∑ i, θ i * (b l i : ℝ) = z l) → False

theorem Base.hollow {f : Family d n} [Nontrivial (Fin n)] (B : Base f k) :
    HollowImage B.b := by
  intro θ pos tot z hz
  obtain ⟨r,hr,hn⟩ := f.nonintegral θ pos tot
  obtain ⟨c,a,ha⟩ := B.span r hr
  apply hn (c + ∑ l, a l * z l)
  simp only [ha,Int.cast_add,Int.cast_sum,Int.cast_mul,mul_add,sum_add_distrib,
    ← sum_mul,tot,one_mul,mul_sum]
  rw [sum_comm]
  apply congrArg ((c:ℝ) + ·)
  apply sum_congr rfl
  intro l _
  simp_rw [mul_left_comm (θ _) (a l:ℝ)]
  rw [← mul_sum,hz]

theorem high {f : Family (d+1) n} (B : Base f k) (hd : d ≤ k) : n ≤ L (d+1) := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le hd
  refine f.highRank (fun i => B.b (Fin.castAdd e i)) (fun i => B.mem _) ?_
  refine B.free.mono fun j hj c a h => ?_
  have he := hj c (Fin.append a (fun _ : Fin e => 0)) (fun i => by
    rw [Fin.sum_univ_add]
    simpa [Fin.append_left,Fin.append_right] using h i)
  exact ⟨he.1,fun i => by simpa using he.2 (Fin.castAdd e i)⟩

theorem Base.positive {f : Family d n} [Nontrivial (Fin n)] (B : Base f k) :
    0 < k := by
  by_contra! hn
  obtain rfl := Nat.eq_zero_of_le_zero hn
  obtain ⟨r,hr,i,j,hij⟩ := f.varies
  obtain ⟨c,a,ha⟩ := B.span r hr
  exact hij (by rw [ha i,ha j]; simp)

theorem Base.segment {f : Family (d+1) n} [Nontrivial (Fin n)] (B : Base f 1) :
    ∃ b, f.Global b ∧ ∃ i j, b i ≠ b j ∧ ∀ t, b t = b i ∨ b t = b j := by
  obtain ⟨r,hr,x,y,hxy⟩ := f.varies
  obtain ⟨i,_,hi⟩ := univ.exists_min_image r univ_nonempty
  obtain ⟨j,_,hj⟩ := univ.exists_max_image r univ_nonempty
  have hij : r i ≠ r j := by
    have := hi x (mem_univ _)
    have := hj x (mem_univ _)
    have := hi y (mem_univ _)
    have := hj y (mem_univ _)
    omega
  refine ⟨r,hr,i,j,hij,?_⟩
  intro t
  by_contra! h
  obtain ⟨s,hs,l,hl⟩ := f.third_level r i t j
    (lt_of_le_of_ne (hi t (mem_univ _)) h.1.symm)
    (lt_of_le_of_ne (hj t (mem_univ _)) h.2)
  obtain ⟨c,a,ha⟩ := B.span r hr
  obtain ⟨e,v,hv⟩ := B.span s hs
  apply hl
  simp only [area,ha,hv,Fin.sum_univ_one]
  ring

theorem Base.failure_lower {f : Family (d+1) n} [Nontrivial (Fin n)] (B : Base f 1)
    (hn : L (d+1) < n) : ¬ Stabilizes d := by
  intro st
  obtain ⟨b,hb,i,j,ne,he⟩ := B.segment
  exact hn.not_ge ((f.two_levels st hb ne he).trans (dimension_step d))

assert_kernel_only nonintegral
assert_kernel_only Base.hollow
assert_kernel_only high
assert_kernel_only Base.positive
assert_kernel_only Base.segment
assert_kernel_only Base.failure_lower
end Zakharov.Family
