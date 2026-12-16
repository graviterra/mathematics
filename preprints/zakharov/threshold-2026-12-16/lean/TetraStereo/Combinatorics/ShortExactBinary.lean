import TetraStereo.Combinatorics.ShortExactCapsPlane

/-!
# A narrow terminal plane gives an integral binary reading

Normalize the two levels in the rational row space before reducing
modulo the auxiliary prime. Two of the three occupied parameter
levels have the same bit, so the bit and the parameter are independent
modulo constants. Their common fibers hold at most four labels.
-/
namespace Zakharov.Transport.Trio
open Finset Last EmptySimplexPacking
variable {n q : ℕ} {A : Matrix (Fin (2+1)) (Fin n) ℤ}

private theorem narrow_row (ha : Short.Rows 126 A) (b : Fin 2 → Row (Fin n))
    (hb : Zakharov.Full b) (mem : ∀ j, (fun i => (b j i : ℚ)) ∈ integralRows A)
    (nw : ¬ Family.Plane.Wide (b 0) (b 1)) (i : Fin n) :
    ∃ R : Row (Fin n), (fun u => (R u : ℚ)) ∈ integralRows A ∧
      (∀ u, R u = 0 ∨ R u = 1) ∧ R i = 0 ∧ ∃ j, R j = 1 := by
  unfold Family.Plane.Wide at nw
  push_neg at nw
  obtain ⟨a,c,nz,s,t,h⟩ := nw
  let r (u) := a * b 0 u + c * b 1 u
  obtain ⟨j,ne⟩ : ∃ j, r i ≠ r j := by
    by_contra! he
    have lo := (hb (-(r i)) ![a,c] fun u => by
      rw [he u]
      simp only [r,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,neg_add_cancel]).2
    exact nz.elim (fun hn => hn (lo 0)) (fun hn => hn (lo 1))
  have values (u) : r u = r i ∨ r u = r j := by
    change ∀ u, r u = s ∨ r u = t at h
    have := h i
    have := h j
    have := h u
    omega
  let R : Row (Fin n) := fun u => if r u = r i then 0 else 1
  refine ⟨R,?_,fun u => by unfold R; split <;> simp,by simp [R],j,by simp [R,ne.symm]⟩
  have hr : (fun u => (r u : ℚ)) ∈ integralRows A := by
    simpa [r,Pi.smul_def,Pi.add_def] using (integralRows A).add_mem
      ((integralRows A).smul_mem (a:ℚ) (mem 0)) ((integralRows A).smul_mem (c:ℚ) (mem 1))
  have one : (fun _ : Fin n => (1 : ℚ)) ∈ integralRows A := by
    apply Submodule.subset_span
    exact ⟨0,by funext l; simp [Matrix.row,ha.one]⟩
  have diff : (r j : ℚ) - r i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne.symm)
  have e : (fun u => (R u : ℚ)) =
      ((r j : ℚ) - r i)⁻¹ • ((fun u => (r u : ℚ)) - (r i : ℚ) • (fun _ => (1:ℚ))) := by
    funext u
    rcases values u with hu|hu
    · simp [R,hu]
    · simp [R,hu,ne.symm,inv_mul_cancel₀ diff]
  rw [e]
  exact (integralRows A).smul_mem _ ((integralRows A).sub_mem hr
    ((integralRows A).smul_mem _ one))

variable [Fact q.Prime] {Z : Fin n → Fin 4 → ZMod q}

private theorem binary_free (hq : 2^1048576 < q) {x R : Row (Fin n)}
    {i j k l : Fin n} (hi : x i = 0) (hj : x j = 1) (hk : x k = 2)
    (bit : ∀ u, R u = 0 ∨ R u = 1) (h₀ : R i = 0) (h₁ : R l = 1)
    (c : ZMod q) (v : Fin 2 → ZMod q)
    (h : ∀ u, c + ∑ r, v r * (![R,x] r u : ZMod q) = 0) :
    c = 0 ∧ ∀ r, v r = 0 := by
  have nz : (2:ZMod q) ≠ 0 := by
    intro e
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (Last.large hq))
      ((ZMod.natCast_eq_zero_iff _ _).mp (by simpa using e))
  have rep : ∃ u w, R u = R w ∧ (x u : ZMod q) ≠ (x w : ZMod q) := by
    have := bit j
    have := bit k
    rcases (show R i = R j ∨ R i = R k ∨ R j = R k by omega) with e|e|e
    · exact ⟨i,j,e,by simp [hi,hj]⟩
    · exact ⟨i,k,e,by simp [hi,hk,nz.symm]⟩
    · refine ⟨j,k,e,fun bad => one_ne_zero (α:=ZMod q) ?_⟩
      rw [hj,hk,Int.cast_one,Int.cast_ofNat] at bad
      linear_combination -bad
  obtain ⟨u,w,eq,ne⟩ := rep
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at h
  have hc : c = 0 := by simpa [hi,h₀] using h i
  have z : v 1 = 0 := by
    have hu := h u
    rw [eq] at hu
    apply (mul_eq_zero.mp (show v 1 * ((x u : ZMod q) - (x w : ZMod q)) = 0 from ?_)).resolve_right
      (sub_ne_zero.mpr ne)
    linear_combination hu - h w
  have y : v 0 = 0 := by simpa [hc,h₁,z] using h l
  exact ⟨hc,fun r => by fin_cases r <;> assumption⟩

theorem binary (hq : 2^1048576 < q) (hy : Hollow q Z) (hr : Root Z A)
    (b : Fin 2 → Row (Fin n)) (hb : Zakharov.Full b)
    (mem : ∀ j, (fun i => (b j i : ℚ)) ∈ integralRows A)
    (nw : ¬ Family.Plane.Wide (b 0) (b 1)) (x : Row (Fin n))
    (xm : (fun i => (x i : ℚ)) ∈ integralRows A)
    (xa : ∃ i, x i = 0) (xb : ∃ i, x i = 1) (xc : ∃ i, x i = 2) :
    ∃ R : Row (Fin n), (fun i => (R i : ℚ)) ∈ integralRows A ∧
      (∀ i, R i = 0 ∨ R i = 1) ∧
      ∀ a t : ℤ, (univ.filter (fun i => R i = a ∧ x i = t)).card ≤ 4 := by
  obtain ⟨i,hi⟩ := xa
  obtain ⟨j,hj⟩ := xb
  obtain ⟨k,hk⟩ := xc
  obtain ⟨R,hm,bit,h₀,l,h₁⟩ := narrow_row hr.1 b hb mem nw i
  have af (r : Fin 2) : Short.affine Z (![R,x] r) := by
    apply saturated_affine_prime hr.1 (small_cost_prime hq (by decide)) hr.2.2
    fin_cases r
    · exact hm
    · exact xm
  refine ⟨R,hm,bit,fun a t => ?_⟩
  rw [← Last.two (p:=q)]
  refine fiber_prime (d:=2) (k:=2) hy ![R,x] af (binary_free hq hi hj hk bit h₀ h₁)
    _ ![a,t] (fun u hu r => ?_)
  obtain ⟨e,g⟩ := (mem_filter.mp hu).2
  fin_cases r
  · exact e
  · exact g

assert_kernel_only binary
#print axioms Zakharov.Transport.Trio.binary
end Zakharov.Transport.Trio
