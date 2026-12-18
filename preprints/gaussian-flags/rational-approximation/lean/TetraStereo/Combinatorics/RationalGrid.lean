import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Rat.Cast.Order

/-!
# Extending a rational grid in one coordinate

A polynomial relation of degree at most `d` across columns on each of
`b + 1` rows persists on every rational row if columns have degree at most `b`.
-/
namespace GridContinue

open Polynomial Finset

theorem extend (d l b : ℕ) (f g : ℕ → Polynomial ℚ)
    (hf : ∀ j < d + 1 + l, (f j).natDegree ≤ b)
    (hg : ∀ i ≤ b, (g i).natDegree ≤ d)
    (hfg : ∀ i ≤ b, ∀ j < d + 1 + l, (f j).eval (i : ℚ) = (g i).eval (j : ℚ))
    (x : ℚ) :
    ∃ h : Polynomial ℚ, h.natDegree ≤ d ∧ ∀ j < d + 1 + l, h.eval (j : ℚ) = (f j).eval x := by
  let s := range (b + 1)
  let v : ℕ → ℚ := Nat.cast
  have hinj : Set.InjOn v s := (Nat.cast_injective (R := ℚ)).injOn
  have hi : ∀ i ∈ s, i ≤ b := fun i hi => Nat.lt_succ_iff.mp (mem_range.mp hi)
  refine ⟨∑ i ∈ s, C ((Lagrange.basis s v i).eval x) * g i, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    exact fun i h => (natDegree_C_mul_le _ _).trans (hg i (hi i h))
  · intro j hj
    have hdeg : (f j).degree < ↑s.card := by
      apply degree_le_natDegree.trans_lt
      norm_cast
      simpa only [s, card_range, Nat.lt_succ_iff] using hf j hj
    rw [Lagrange.eq_interpolate_of_eval_eq (fun i => (g i).eval (j : ℚ)) hinj hdeg
      (fun i h => hfg i (hi i h) j hj), Lagrange.interpolate_apply, eval_finset_sum, eval_finset_sum]
    apply sum_congr rfl
    intro i _
    simp only [eval_mul, eval_C, mul_comm]

#print axioms extend

end GridContinue

/-!
# Three cuts on a triangular grid

The finite space is an array supported on i+j ≤ N. A shifted row cut
is weighted polynomial interpolation in the first coordinate. A column
cut uses the same weights in the second coordinate.
-/
namespace Graviterra.RationalGrid
open Polynomial Finset
noncomputable section

def Good (t : ℚ) : Prop := ∀ n : ℕ, t + n ≠ 0

def factor (t : ℚ) (k : ℕ) : ℚ[X] :=
  ∏ r ∈ range k, (X + C (t + r))

theorem degree_bound (t : ℚ) (k : ℕ) : (factor t k).natDegree ≤ k := by
  unfold factor
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_add_C _)]
  simp only [natDegree_X_add_C, sum_const, card_range, smul_eq_mul, mul_one, le_refl]

theorem value (t : ℚ) (k : ℕ) (x : ℚ) :
    (factor t k).eval x = ∏ r ∈ range k, (x+(t+r)) := by
  simp [factor,eval_prod]

theorem nz {t : ℚ} (ht : Good t) (n k : ℕ) :
    (factor t k).eval (n : ℚ) ≠ 0 := by
  rw [value]
  refine prod_ne_zero_iff.mpr fun r _ => ?_
  rw [show (n:ℚ)+(t+r) = t + ((n+r : ℕ) : ℚ) by push_cast; ring]
  exact ht _

theorem shift_rule (t : ℚ) (c k i j : ℕ) :
    (factor t (c+k)).eval ((i:ℚ)+j) =
      (factor t c).eval ((i:ℚ)+j) * (factor (t+c+j) k).eval (i:ℚ) := by
  rw [value,value,value,prod_range_add]
  congr 1
  refine prod_congr rfl fun h _ => ?_
  push_cast
  ring

/-- Two disjoint strings of zeros determine a univariate polynomial. -/
theorem roots_two (f : ℚ[X]) (m n : ℕ) (x y : ℕ → ℚ)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ i j, x i ≠ y j)
    (a : ∀ i < m, f.eval (x i) = 0) (b : ∀ j < n, f.eval (y j) = 0)
    (d : f.natDegree < m + n) : f = 0 := by
  let u : Fin m ⊕ Fin n → ℚ := Sum.elim (fun i => x i) (fun j => y j)
  have hu : Function.Injective u := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (Fin.ext (hx h))
    · exact (hxy _ _ h).elim
    · exact (hxy _ _ h.symm).elim
    · exact congrArg Sum.inr (Fin.ext (hy h))
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero f hu
  · rintro (i|j)
    · exact a _ i.isLt
    · exact b _ j.isLt
  · simpa using d

/-- Values are padded by zeros on the rest of the square. -/
def Cut (N a : ℕ) (v : ℕ → ℕ → ℚ) : Prop :=
  ∀ i j : ℕ, N < a + i + j → v i j = 0

def Rows (N b : ℕ) (t : ℚ) (v : ℕ → ℕ → ℚ) : Prop :=
  ∃ f : ℕ → ℚ[X], (∀ j, (f j).natDegree ≤ N-b) ∧
    ∀ i ≤ N, ∀ j ≤ N, v i j = (factor t b).eval ((i:ℚ)+j) * (f j).eval (i:ℚ)

theorem kill_row {N b : ℕ} {t : ℚ} (ht : Good t) {v : ℕ → ℕ → ℚ}
    (hb : b ≤ N) (hp : Rows N b t v) (j : ℕ) (hj : j ≤ N)
    (h : ∀ i ≥ b, v i j = 0) (i : ℕ) (hi : i ≤ N) : v i j = 0 := by
  obtain ⟨f,df,hf⟩ := hp
  have eq : f j = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero (f j)
      (f:=fun l : Fin (N-b+1) => ((b+l.val : ℕ) : ℚ))
    · intro l m he
      exact Fin.ext (Nat.add_left_cancel (Nat.cast_injective (R:=ℚ) he))
    · intro l
      have hl := l.isLt
      have he := hf (b+l.val) (by omega) j (by omega)
      rw [h _ (by omega), ← Nat.cast_add] at he
      exact (mul_eq_zero.mp he.symm).resolve_left (nz ht _ _)
    · rw [Fintype.card_fin]
      exact Nat.lt_succ_of_le (df j)
  rw [hf i (by omega) j (by omega),eq,eval_zero,mul_zero]

theorem row_vanish {N a b : ℕ} {t : ℚ} (ht : Good t) {v : ℕ → ℕ → ℚ}
    (h : Cut N a v) (hb : b ≤ N) (hp : Rows N b t v) (j : ℕ)
    (hj : N < a+b+j) (i : ℕ) : v i j = 0 := by
  by_cases hz : N < a+i+j
  · exact h i j hz
  refine kill_row ht hb hp j (by omega) ?_ i (by omega)
  exact fun x hx => h x _ (by omega)

#print axioms row_vanish

theorem zeros {s n l : ℕ} {p : ℚ[X]} (hd : p.natDegree < n+l)
    (hz : ∀ i < n, p.eval ((s+i:ℕ):ℚ) = 0)
    (he : ∃ u : ℕ, u+l ≤ s ∧ ∀ i < l, p.eval ((u+i:ℕ):ℚ) = 0) :
    p = 0 := by
  obtain ⟨u,hu,h⟩ := he
  let x : Fin n ⊕ Fin l → ℚ := Sum.elim (fun i => ((s+i.val:ℕ):ℚ))
    (fun i => ((u+i.val:ℕ):ℚ))
  have xi : Function.Injective x := by
    rintro (i|i) (j|j) ha <;> simp only [x, Sum.elim_inl, Sum.elim_inr, Nat.cast_inj, Sum.inl.injEq, Sum.inr.injEq] at ha ⊢ <;> first | exact Fin.ext (Nat.add_left_cancel ha) | exfalso; omega
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero p xi
  · rintro (i|i)
    · exact hz _ i.isLt
    · exact h _ i.isLt
  · simpa using hd

theorem disappear {N c k d : ℕ} {t : ℚ} (ht : Good t)
    (hn : c+k+c+d ≤ N) (h₁ : d < k) (h₂ : 2*d < c)
    (f g : ℕ → ℚ[X])
    (df : ∀ j, (f j).natDegree ≤ N-c) (dg : ∀ i, (g i).natDegree ≤ N-c)
    (matchGrid : ∀ i ≤ N, ∀ j ≤ N, (f j).eval (i:ℚ) = (g i).eval (j:ℚ))
    (xempty : ∀ i ≤ N, ∀ j ≤ N, c+k+d < i → (f j).eval (i:ℚ) = 0)
    (yempty : ∀ i ≤ N, ∀ j ≤ N, c+d < j → (f j).eval (i:ℚ) = 0)
    (diag : ∀ j ≤ N, ∀ r < k, (f j).eval (-(t+c+j+r)) = 0) :
    ∀ j ≤ N, f j = 0 := by
  have rows (j : ℕ) (hj : j ≤ N) (hb : c+d < j) : f j = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero (f j)
      (f:=fun i : Fin (N+1) => (i.val:ℚ))
    · exact fun _ _ he => Fin.ext (Nat.cast_injective he)
    · intro i
      exact yempty _ (Nat.lt_succ_iff.mp i.isLt) j hj hb
    · rw [Fintype.card_fin]
      have := df j
      omega
  have vanished (z : ℕ) (hz : d ≤ z) (hb : z < c+k) (j : ℕ) (hj : j ≤ N) :
      (f j).eval (-(t+c+z)) = 0 := by
    obtain ⟨h,dh,hh⟩ := GridContinue.extend (N-c) c (N-c) f g
      (fun j _ => df j) (fun i _ => dg i)
      (fun i _ j _ => matchGrid i (by omega) j (by omega)) (-(t+c+z))
    have zero : h = 0 := by
      apply zeros (s:=c+d+1) (n:=N-(c+d)) (l:=d+1) (by omega)
      · intro i hi
        rw [hh _ (by omega),rows _ (by omega) (by omega),eval_zero]
      · refine ⟨z+1-k,by omega,?_⟩
        intro i hi
        let j' := z+1-k+i
        have le : j' ≤ z := by unfold j'; omega
        have eq : (z:ℚ) = (j':ℚ) + ((z-j':ℕ):ℚ) := by
          rw [← Nat.cast_add,Nat.add_sub_of_le le]
        rw [hh _ (by omega)]
        convert diag j' (by unfold j'; omega) (z-j') (by unfold j'; omega) using 2
        rw [eq, add_assoc (t+(c:ℚ)) (j':ℚ)]
    rw [← hh _ (by omega),zero,eval_zero]
  intro j hj
  apply roots_two (f j) (N-(c+k+d)) (c+k-d)
    (fun i => ((c+k+d+1+i:ℕ):ℚ)) (fun i => -(t+c+((d+i:ℕ):ℚ)))
  · intro i j h
    simpa using h
  · intro i j h
    simpa using h
  · intro i j he
    have h := ht (c+k+d+1+i+c+(d+j))
    push_cast at he h
    exact h (by linarith)
  · exact fun i hi => xempty _ (by omega) j hj (by omega)
  · exact fun i hi => vanished _ (by omega) (by omega) j hj
  · have := df j
    omega

#print axioms disappear

theorem grid_zero {N a c k d : ℕ} {t : ℚ} {v : ℕ → ℕ → ℚ}
    (ht : Good t) (hn : N = a+(c+k)+c+d) (hd : d < k) (hc : 2*d < c)
    (hp : Cut N a v) (hx : Rows N (c+k) t v) (hy : Rows N c t (fun i j => v j i)) :
    v = 0 := by
  have hp' : Cut N a (fun i j => v j i) := fun i j h => hp j i (by omega)
  have xe (i j : ℕ) (hi : c+k+d < i) := row_vanish ht hp' (by omega) hy i (by omega) j
  have ye (i j : ℕ) (hj : c+d < j) := row_vanish ht hp (by omega) hx j (by omega) i
  obtain ⟨F,dF,hF⟩ := hx
  obtain ⟨G,dG,hG⟩ := hy
  let f := fun j : ℕ => factor (t+c+j) k * F j
  have df (j : ℕ) : (f j).natDegree ≤ N-c := by
    apply natDegree_mul_le.trans
    have := dF j
    have := degree_bound (t+c+j) k
    omega
  have he (i : ℕ) (hi : i ≤ N) (j : ℕ) (hj : j ≤ N) :
      v i j = (factor t c).eval ((i:ℚ)+j) * (f j).eval (i:ℚ) := by
    rw [hF i hi j hj,shift_rule,mul_assoc]
    simp only [f,eval_mul]
  have hnz (i j : ℕ) : (factor t c).eval ((i:ℚ)+j) ≠ 0 := by
    rw [← Nat.cast_add]
    exact nz ht _ _
  have kill (i : ℕ) (hi : i ≤ N) (j : ℕ) (hj : j ≤ N) (hz : v i j = 0) :
      (f j).eval (i:ℚ) = 0 := by
    rw [he i hi j hj] at hz
    exact (mul_eq_zero.mp hz).resolve_left (hnz i j)
  have eq : ∀ j ≤ N, f j = 0 := by
    apply disappear ht (N:=N) (by omega) hd hc f G df dG
    · intro i hi j hj
      apply mul_left_cancel₀ (hnz i j)
      rw [← he i hi j hj,add_comm (i:ℚ)]
      exact hG j hj i hi
    · exact fun i hi j hj h => kill i hi j hj (xe i j h)
    · exact fun i hi j hj h => kill i hi j hj (ye i j h)
    · intro j _ r hr
      simp only [f,eval_mul,value]
      exact mul_eq_zero_of_left (prod_eq_zero (mem_range.mpr hr) (by ring)) _
  funext i j
  change v i j = 0
  by_cases h : N < a+i+j
  · exact hp i j h
  rw [he i (by omega) j (by omega),eq j (by omega),eval_zero,mul_zero]

#print axioms grid_zero


/-- Even outside the vanishing range, the corner values determine the array. -/
theorem corner_zero {N a b c : ℕ} {t : ℚ} {v : ℕ → ℕ → ℚ}
    (ht : Good t) (hb : b ≤ N) (hc : c ≤ N) (hp : Cut N a v)
    (hx : Rows N b t v) (hy : Rows N c t (fun i j => v j i))
    (h : ∀ i ≥ b, ∀ j ≥ c, a+i+j ≤ N → v i j = 0) : v = 0 := by
  funext i j
  change v i j = 0
  by_cases h' : N < a+i+j
  · exact hp i j h'
  refine kill_row ht hc hy i (by omega) ?_ j (by omega)
  intro y hcy
  by_cases hz : N < a+i+y
  · exact hp i y hz
  refine kill_row ht hb hx y (by omega) ?_ i (by omega)
  intro x hbx
  exact if he : a+x+y ≤ N then h x hbx y hcy he else hp x y (by omega)

#print axioms corner_zero


open Module
abbrev ArraySpace := ℕ → ℕ → ℚ
abbrev Space := Submodule ℚ ArraySpace

def corner (N a b c : ℕ) : Finset (ℕ × ℕ) :=
  (((range (N+1)) ×ˢ (range (N+1))).filter
    (fun p => b ≤ p.1 ∧ c ≤ p.2 ∧ a+p.1+p.2 ≤ N))

def Fits (N a b c : ℕ) (t : ℚ) (S : Space) : Prop :=
  Good t ∧ (∀ v ∈ S, Cut N a v ∧ Rows N b t v ∧ Rows N c t (fun i j => v j i)) ∧
    (N < b ∨ N < c → S = ⊥)

theorem corner_bound {N a b c : ℕ} {t : ℚ} {S : Space} (fit : Fits N a b c t S) :
    finrank ℚ S ≤ (corner N a b c).card := by
  by_cases h : N < b ∨ N < c
  · rw [fit.2.2 h]
    simp
  let L : S →ₗ[ℚ] (↥(corner N a b c) → ℚ) :=
    { toFun := fun v p => v.val p.val.1 p.val.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro v hv
    obtain ⟨hp,hx,hy⟩ := fit.2.1 v.val v.property
    apply Subtype.ext
    apply corner_zero fit.1 (by omega) (by omega) hp hx hy
    intro i hi j hj he
    have hm : (i,j) ∈ corner N a b c := by
      simp only [corner,mem_filter,mem_product,mem_range]
      exact ⟨⟨by omega,by omega⟩,hi,hj,he⟩
    exact congrFun hv ⟨(i,j),hm⟩
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

theorem window_zero {r N : ℕ} {t : ℚ} {S : Space} (hr : 0 < r)
    (lo : 33*r ≤ N) (hi : N ≤ 36*r) (fit : Fits N (9*r) (15*r) (9*r) t S) :
    S = ⊥ := by
  apply eq_bot_iff.mpr
  intro v hv
  obtain ⟨hp,hx,hy⟩ := fit.2.1 v hv
  rw [show 15*r = 9*r+6*r by omega] at hx
  exact grid_zero (d:=N-33*r) fit.1 (by omega) (by omega) (by omega) hp hx hy

theorem many {r N : ℕ} (lo : 35*r ≤ N) :
    r*r ≤ (corner N (9*r) (15*r) (9*r)).card := by
  let s := range r ×ˢ range r
  let e := fun p : ℕ × ℕ => (15*r+p.1,9*r+p.2)
  have inj : Function.Injective e := by
    rintro ⟨i,j⟩ ⟨k,l⟩ he
    simpa [e] using he
  have sub : s.image e ⊆ corner N (9*r) (15*r) (9*r) := by
    intro p hp
    obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp hp
    simp only [s,mem_product,mem_range] at h
    simp only [e,corner,mem_filter,mem_product,mem_range]
    omega
  simpa [card_image_of_injective _ inj,s] using card_le_card sub

#print axioms corner_bound
#print axioms window_zero
#print axioms many


def deficit (r N : ℕ) (S : Space) : ℚ :=
  ((corner N (9*r) (15*r) (9*r)).card:ℚ) - finrank ℚ S

theorem mix {r M : ℕ} {t : ℕ → ℚ} {S : ℕ → Space} (hr : 0 < r) (hM : 36*r ≤ M)
    (fit : ∀ N < M, Fits N (9*r) (15*r) (9*r) (t N) (S N))
    (w : ℕ → ℚ) (hw : ∀ N < M, 0 ≤ w N)
    (p : ℚ) (h : ∀ N ∈ Ico (35*r) (36*r), p ≤ w N) :
    p * (r:ℚ)^3 ≤ ∑ N ∈ range M, w N * deficit r N (S N) := by
  have sub : Ico (35*r) (36*r) ⊆ range M := by
    intro N hN
    simp only [mem_Ico,mem_range] at *
    omega
  calc
    _ = ∑ _N ∈ Ico (35*r) (36*r), p * ((r:ℚ)*r) := by
      rw [sum_const, Nat.card_Ico,show 36*r - 35*r = r by omega,nsmul_eq_mul]
      ring
    _ ≤ ∑ N ∈ Ico (35*r) (36*r), w N * deficit r N (S N) := by
      apply sum_le_sum
      intro N hN
      have f := fit N (mem_range.mp (sub hN))
      have hn := mem_Ico.mp hN
      have b : (r:ℚ)*r ≤ deficit r N (S N) := by
        unfold deficit
        rw [window_zero hr (by omega) (by omega) f]
        simp only [finrank_bot,Nat.cast_zero,sub_zero]
        exact_mod_cast many hn.1
      exact mul_le_mul (h N hN) b (mul_self_nonneg _) (hw N (mem_range.mp (sub hN)))
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg sub
      intro N hN _
      have hn := mem_range.mp hN
      exact mul_nonneg (hw N hn) (sub_nonneg.mpr (Nat.cast_le.mpr (corner_bound (fit N hn))))

def ratio (r : ℕ) : ℚ := 1-1/(18*r:ℚ)

theorem weight {r : ℕ} (hr : 0 < r) (N : ℕ) (hn : N ≤ 36*r) :
    (1-ratio r)^3 / 16 ≤ (1-ratio r)^3 * ratio r^N := by
  have hR : (1:ℚ) ≤ r := by exact_mod_cast hr
  have hb : 0 ≤ ratio r := sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by linarith))
  have hu : ratio r ≤ 1 := sub_le_self _ (by apply div_nonneg <;> linarith)
  have b : (1:ℚ)/2 ≤ ratio r^(9*r) := by
    have hl : -2 ≤ -(1/(18*r:ℚ)) := by unfold ratio at hb; linarith
    unfold ratio
    rw [sub_eq_add_neg]
    apply le_trans _ (one_add_mul_le_pow hl (9*r))
    push_cast
    field_simp
    linarith
  rw [div_eq_mul_one_div]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (sub_nonneg.mpr hu) _)
  calc
    _ = ((1:ℚ)/2)^4 := by norm_num
    _ ≤ (ratio r^(9*r))^4 := pow_le_pow_left₀ (by norm_num) b 4
    _ = ratio r^(36*r) := by rw [←pow_mul,show 9*r*4=36*r by omega]
    _ ≤ ratio r^N := pow_le_pow_of_le_one hb hu hn

#print axioms mix
#print axioms weight


/-- A positive loss independent of the mesh, even for finite
truncations of the geometric weights containing the tested interval. -/
theorem uniform_gap {r M : ℕ} {t : ℕ → ℚ} {S : ℕ → Space} (hr : 0 < r)
    (hM : 36*r ≤ M) (fit : ∀ N < M, Fits N (9*r) (15*r) (9*r) (t N) (S N)) :
    (1:ℚ)/93312 ≤
      ∑ N ∈ range M, (1-ratio r)^3 * (ratio r)^N * deficit r N (S N) := by
  have hR : (1:ℚ) ≤ r := by exact_mod_cast hr
  have hb : 0 ≤ ratio r := sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by linarith))
  have hu : ratio r ≤ 1 := sub_le_self _ (by apply div_nonneg <;> linarith)
  have he : (1:ℚ)/93312 = (1-ratio r)^3 / 16 * (r:ℚ)^3 := by
    unfold ratio
    rw [sub_sub_cancel]
    field_simp
    ring
  rw [he]
  exact mix hr hM fit _
    (fun N _ => mul_nonneg (pow_nonneg (sub_nonneg.mpr hu) _) (pow_nonneg hb _))
    _ (fun N hN => weight hr N (le_of_lt (mem_Ico.mp hN).2))

#print axioms uniform_gap


/-- An arbitrary transverse column condition on the bottom two rows. -/
def PairOfRows (e : ℕ → ℚ) (v : ArraySpace) : Prop :=
  ∀ i, v i 1 = e i * v i 0

theorem slide (t : ℚ) (i b : ℕ) :
    (t+i) * (factor t b).eval ((i:ℚ)+1) =
      (t+i+b) * (factor t b).eval (i:ℚ) := by
  have h := shift_rule t 1 b i 0
  rw [add_comm 1 b,shift_rule] at h
  have h' : (factor (t+1) b).eval (i:ℚ) = (factor t b).eval ((i:ℚ)+1) := by
    rw [value,value]
    refine prod_congr rfl fun r _ => ?_
    ring
  simp only [Nat.cast_zero,add_zero,Nat.cast_one,h',show ∀ x, factor x 1 = X+C x
    by intro x; simp [factor],eval_add,eval_X,eval_C] at h
  rw [add_comm t (i:ℚ),← h]
  ring

theorem two_rows {N a b : ℕ} {t : ℚ} {v : ArraySpace} {e : ℕ → ℚ}
    (ht : Good t) (hn : N = a+b+1) (hb : 0 < b)
    (he : ∀ i, e i ≠ 0) (hp : Cut N a v) (hx : Rows N b t v)
    (hy : PairOfRows e v) (hv : v ≠ 0) :
    e 0 * t * (t+1+b) = e 1 * (t+1) * (t+b) := by
  obtain ⟨f,df,hf⟩ := hx
  have top (j : ℕ) (hj : j ≤ 1) (i : ℕ) (hi : b < i) (hi' : i ≤ N) :
      (f j).eval (i:ℚ) = 0 := by
    have h : v i 1 = 0 := hp _ _ (by omega)
    have heq : v i j = 0 := by
      rcases Nat.eq_zero_or_pos j with rfl|hj'
      · rw [hy i] at h
        exact (mul_eq_zero.mp h).resolve_left (he i)
      · rwa [show j = 1 by omega]
    rw [hf i hi' j (by omega),← Nat.cast_add] at heq
    exact (mul_eq_zero.mp heq).resolve_left (nz ht _ _)


  have nzrow (i : ℕ) (hi : i ≤ b) : (f 0).eval (i:ℚ) ≠ 0 := by
    intro h
    have hz : f 0 = 0 := by
      apply zeros (s:=b+1) (n:=N-b) (l:=1) (by have := df 0; omega)
      · exact fun _ _ => top 0 (by omega) _ (by omega) (by omega)
      · exact ⟨i,by omega,fun l hl => by rwa [show l = 0 by omega,Nat.add_zero]⟩
    apply hv
    funext x y
    change v x y = 0
    by_cases hxy : N < a+x+y
    · exact hp x y hxy
    have hvx : v x 0 = 0 := by rw [hf x (by omega) 0 (by omega),hz,eval_zero,mul_zero]
    by_cases h' : 1 < y
    · exact row_vanish ht hp (b:=b) (by omega) ⟨f,df,hf⟩ y (by omega) x
    rcases Nat.eq_zero_or_pos y with rfl|hy'
    · exact hvx
    rw [show y = 1 by omega,hy x,hvx,mul_zero]
  have line : C ((f 1).eval 0) * f 0 - C ((f 0).eval 0) * f 1 = 0 := by
    apply zeros (s:=b+1) (n:=N-b) (l:=1)
    · apply lt_of_le_of_lt (natDegree_sub_le _ _)
      exact Nat.lt_succ_of_le (max_le ((natDegree_C_mul_le _ _).trans (df 0))
        ((natDegree_C_mul_le _ _).trans (df 1)))
    · intro i hi
      simp only [eval_sub,eval_mul,top 0 (by omega) (b+1+i) (by omega) (by omega),
        top 1 (by omega) (b+1+i) (by omega) (by omega),mul_zero,sub_self]
    · refine ⟨0,by omega,?_⟩
      intro i hi
      rw [show i = 0 by omega]
      simp [mul_comm]
  have rel (i : ℕ) (hi : i ≤ 1) :
      e i * (t+i) * (f 0).eval (i:ℚ) = (t+i+b) * (f 1).eval (i:ℚ) := by
    have h := hy i
    rw [hf i (by omega) 1 (by omega),hf i (by omega) 0 (by omega),Nat.cast_zero,
      Nat.cast_one,add_zero] at h
    apply mul_left_cancel₀ (nz ht i b)
    calc
      _ = (t+i) * (e i * ((factor t b).eval (i:ℚ) * (f 0).eval (i:ℚ))) := by ring
      _ = _ := by rw [← h,← mul_assoc,slide]; ring
  have x := rel 0 (by omega)
  have y := rel 1 (by omega)
  have z := congrArg (eval (1:ℚ)) line
  have x0 := nzrow 0 (by omega)
  have x1 := nzrow 1 hb
  simp only [eval_sub,eval_mul,eval_C,eval_zero,Nat.cast_zero,Nat.cast_one,add_zero] at x y z x0 x1
  apply mul_right_cancel₀ (mul_ne_zero x0 x1)
  calc
    _ = (e 0*t*(f 0).eval 0) * (t+1+b) * (f 0).eval 1 := by ring
    _ = (t+b)*(t+1+b)*((f 1).eval 0 * (f 0).eval 1) := by rw [x]; ring
    _ = (t+b)*(f 0).eval 0*((t+1+b)*(f 1).eval 1) := by rw [sub_eq_zero.mp z]; ring
    _ = _ := by rw [← y]; ring

#print axioms two_rows


/-- Fix the columns, without prescribing how their multipliers depend on the
column index. At level a+b+1=N, at most one positive b can survive. -/
theorem at_most_one {N a b a' b' : ℕ} {t : ℚ} {v v' : ArraySpace} {e : ℕ → ℚ}
    (ht : Good t) (he : ∀ i, e i ≠ 0)
    (hn : N = a+b+1) (hb : 0 < b) (hp : Cut N a v) (hx : Rows N b t v)
    (hy : PairOfRows e v) (hv : v ≠ 0)
    (hn' : N = a'+b'+1) (hb' : 0 < b') (hp' : Cut N a' v') (hx' : Rows N b' t v')
    (hy' : PairOfRows e v') (hv' : v' ≠ 0) :
    b = b' := by
  have h := two_rows ht hn hb he hp hx hy hv
  have h' := two_rows ht hn' hb' he hp' hx' hy' hv'
  have h0 : t ≠ 0 := by simpa using ht 0
  have kill : e 0 * t * ((b:ℚ)-b') = 0 := by
    calc
      _ = e 0*t*(t+1+b')*(t+b) - e 0*t*(t+1+b)*(t+b') := by ring
      _ = _ := by rw [h,h']; ring
  exact Nat.cast_injective (R:=ℚ)
    (sub_eq_zero.mp ((mul_eq_zero.mp kill).resolve_left (mul_ne_zero (he _) h0)))

#print axioms at_most_one

end
end Graviterra.RationalGrid
