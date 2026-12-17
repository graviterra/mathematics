import TetraStereo.Combinatorics.WideProjection

/-! # Simultaneous bases in arbitrary codimension -/
namespace Zakharov.Family
open Filter Finset
open scoped Classical
variable {d e n D : ℕ}

private theorem full {K : Type} [Field K] [Fintype K] (size : d+e = D)
    (w : Fin d → Fin D → K)
    (hi : ∀ a : Fin d → K, (∀ l, ∑ k, a k * w k l = 0) → ∀ k, a k = 0) :
    ∃ y : Fin e → Fin D → K, ∀ v : Fin D → K, ∃ t : Fin e → K, ∃ a : Fin d → K,
      ∀ l, v l = (∑ j, t j * y j l) + ∑ k, a k * w k l := by
  induction e generalizing d with
  | zero =>
    simp only [Nat.add_zero] at size
    subst D
    let T (a : Fin d → K) (l : Fin d) := ∑ k, a k * w k l
    have inj : Function.Injective T := by
      intro a b h
      have hz := hi (fun k => a k - b k) (fun l => by
        simp only [sub_mul,sum_sub_distrib]
        exact sub_eq_zero.mpr (congrFun h l))
      exact funext fun k => sub_eq_zero.mp (hz k)
    refine ⟨0,fun v => ?_⟩
    obtain ⟨a,ha⟩ := Finite.surjective_of_injective inj v
    exact ⟨0,a,fun l => by simpa using (congrFun ha l).symm⟩
  | succ e ih =>
    let T (a : Fin d → K) (l : Fin D) := ∑ k, a k * w k l
    have gap : ¬ Function.Surjective T := by
      intro surj
      have he := Fintype.card_le_of_surjective T surj
      rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at he
      exact (pow_lt_pow_right₀ (Fintype.one_lt_card (α := K)) (show d < D by omega)).not_ge he
    unfold Function.Surjective at gap
    push_neg at gap
    obtain ⟨y,hy⟩ := gap
    let W : Fin (d+1) → Fin D → K := Fin.cons y w
    have ind (a : Fin (d+1) → K) (h : ∀ l, ∑ k, a k * W k l = 0) : ∀ k, a k = 0 := by
      simp only [Fin.sum_univ_succ,W,Fin.cons_zero,Fin.cons_succ] at h
      have h0 : a 0 = 0 := by
        by_contra hn
        apply hy (fun k => (a 0)⁻¹ * (-a k.succ))
        funext l
        simp only [T,mul_assoc,← mul_sum,neg_mul,sum_neg_distrib]
        rw [← eq_neg_of_add_eq_zero_left (h l),inv_mul_cancel_left₀ hn]
      simp only [h0,zero_mul,zero_add] at h
      intro i
      exact Fin.cases h0 (hi (fun k => a k.succ) h) i
    obtain ⟨V,hV⟩ := ih (d := d+1) (by omega) W ind
    refine ⟨Fin.cons y V,fun v => ?_⟩
    obtain ⟨t,a,ha⟩ := hV v
    refine ⟨Fin.cons (a 0) t,fun k => a k.succ,fun l => ?_⟩
    simp only [ha,Fin.sum_univ_succ,W,Fin.cons_zero,Fin.cons_succ]
    ac_rfl

theorem many_fields {K : Type} [Field K] [Fintype K]
    (X : Fin n → Fin (d+e) → K) (b : Fin d → Fin n → K)
    (h : ∀ k, ∃ c : K, ∃ a : Fin (d+e) → K, ∀ i, b k i = c + ∑ j, a j * X i j)
    (hi : ∀ c : K, ∀ a : Fin d → K,
      (∀ i, c + ∑ k, a k * b k i = 0) → c = 0 ∧ ∀ k, a k = 0) :
    ∃ y : Fin e → Fin n → K, ∀ r : Fin n → K,
      (∃ c : K, ∃ a : Fin (d+e) → K, ∀ i, r i = c + ∑ k, a k * X i k) →
      ∃ t : Fin e → K, ∃ c : K, ∃ a : Fin d → K, ∀ i, r i = (∑ j, t j * y j i) + (c + ∑ k, a k * b k i) := by
  choose C w hw using h
  have decomp (a : Fin d → K) (i : Fin n) : ∑ k, a k * b k i =
      (∑ k, a k * C k) + ∑ l, (∑ k, a k * w k l) * X i l := by
    simp only [hw, mul_add, mul_sum, Finset.sum_mul, mul_assoc, sum_add_distrib]
    rw [sum_comm (s := univ) (t := univ) (f := fun k l => a k * (w k l * X i l))]
  have ind (a : Fin d → K) (ha : ∀ l, ∑ k, a k * w k l = 0) : ∀ k, a k = 0 := by
    apply (hi (-(∑ k, a k * C k)) a ?_).2
    intro i
    simp [decomp,ha]
  obtain ⟨v,hv⟩ := full (D := d+e) (e := e) rfl w ind
  refine ⟨fun j i => ∑ l, v j l * X i l,?_⟩
  rintro r ⟨c,u,hu⟩
  obtain ⟨t,a,ha⟩ := hv u
  refine ⟨t,c-∑ k, a k*C k,a,fun i => ?_⟩
  simp only [hu, ha, decomp, add_mul, mul_assoc, sum_add_distrib, mul_sum,Finset.sum_mul]
  rw [sum_comm (s := univ) (t := univ) (f := fun l j => t j * (v j l * X i l))]
  ring

theorem complements (f : Family (d+e) n) (b : Fin d → Fin n → ℤ)
    (h : ∀ i, f.data (fun _ => True) (b i))
    (hi : ∀ᶠ j in (u : Filter ℕ), ∀ c : ZMod (f.p j), ∀ a : Fin d → ZMod (f.p j),
      (∀ i, c + ∑ k, a k * (b k i : ZMod (f.p j)) = 0) → c = 0 ∧ ∀ k, a k = 0) :
    ∀ᶠ j in (u : Filter ℕ), ∃ y : Fin e → Fin n → ZMod (f.p j), ∀ r : Fin n → ZMod (f.p j),
      (∃ c : ZMod (f.p j), ∃ a : Fin (d+e) → ZMod (f.p j), ∀ i, r i = c + ∑ k, a k * f.X j i k) →
      ∃ t : Fin e → ZMod (f.p j), ∃ c : ZMod (f.p j), ∃ a : Fin d → ZMod (f.p j),
        ∀ i, r i = (∑ l, t l * y l i) + (c + ∑ k, a k * (b k i : ZMod (f.p j))) := by
  have h' := eventually_all.mpr (fun k => (f.affine _ _).mp (h k))
  refine (h'.and hi).mono fun j hj => ?_
  letI : Fact (f.p j).Prime := ⟨f.prime j⟩
  apply many_fields (f.X j) (fun k i => (b k i : ZMod (f.p j))) _ hj.2
  intro k
  obtain ⟨c,a,ha⟩ := hj.1 k
  exact ⟨c,a,fun i => ha i trivial⟩

assert_kernel_only many_fields
assert_kernel_only complements
end Zakharov.Family
