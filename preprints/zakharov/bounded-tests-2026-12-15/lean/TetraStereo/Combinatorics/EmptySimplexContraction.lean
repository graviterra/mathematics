import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import TetraStereo.Combinatorics.EmptySimplexPacking

/-!
# A uniform weak zero-sum bound by translating polynomial functions

Only the degree filtration on functions is needed. Translation against a
weight killing all monomials below order r lowers this filtration by r.
-/
namespace EmptySimplex.Contraction

open Finset
variable {r p : ℕ} {ι : Type} [Fintype ι]

abbrev Space (p r : ℕ) := Fin r → ZMod p

inductive Low : ℤ → (Space p r → ZMod p) → Prop where
  | zero (d : ℤ) : Low d (fun _ ↦ 0)
  | constant {d : ℤ} (hd : 0 ≤ d) (c : ZMod p) : Low d (fun _ ↦ c)
  | add {d : ℤ} {f g} : Low d f → Low d g → Low d (fun x ↦ f x + g x)
  | step {d : ℤ} {f} (i : Fin r) : Low d f → Low (d+1) (fun x ↦ x i * f x)

theorem low_const {d : ℤ} {f : Space p r → ZMod p} (h : Low d f) (hd : d ≤ 0) :
    ∀ x y, f x = f y ∧ (d < 0 → f x = 0) := by
  induction h with
  | zero d => simp
  | constant h c => simp [not_lt.mpr h]
  | add _ _ h1 h2 =>
    intro x y
    obtain ⟨hxy,hx⟩ := h1 hd x y
    obtain ⟨hzy,hz⟩ := h2 hd x y
    exact ⟨by simp only [hxy,hzy], fun h ↦ by simp only [hx h,hz h,add_zero]⟩
  | @step d f i h ih =>
    intro x y
    have hneg : d < 0 := by omega
    simp [(ih hneg.le x x).2 hneg,(ih hneg.le y y).2 hneg]

theorem low_mul {d e : ℤ} {f g : Space p r → ZMod p} (hf : Low d f) (hg : Low e g) :
    Low (d+e) (fun x ↦ f x * g x) := by
  induction hf with
  | zero d => simpa using (Low.zero (p := p) (r := r) (d+e))
  | @constant d hd c =>
    induction hg with
    | zero e => simpa using (Low.zero (p := p) (r := r) (d+e))
    | constant he b => exact Low.constant (add_nonneg hd he) (c*b)
    | add _ _ h1 h2 => simp_rw [mul_add]; exact h1.add h2
    | @step e g i h ih =>
      rw [← add_assoc]
      simp_rw [mul_left_comm c]
      exact ih.step i
  | add _ _ h1 h2 => simp_rw [add_mul]; exact h1.add h2
  | @step d f i h ih =>
    rw [show d+1+e=d+e+1 by omega]
    simp_rw [mul_assoc]
    exact ih.step i

def mon (l : List (Fin r)) (v : Space p r) := (l.map v).prod

def Kills (v : ι → Space p r) (w : ι → ZMod p) (k : ℤ) :=
  ∀ l : List (Fin r), (l.length : ℤ) < k → ∑ i, w i * mon l (v i) = 0

def shift (v : ι → Space p r) (w : ι → ZMod p) (f : Space p r → ZMod p)
    (x : Space p r) := ∑ i, w i * f (x + v i)

theorem degree_drop {v : ι → Space p r} {w : ι → ZMod p} {k d : ℤ}
    {f : Space p r → ZMod p} (hf : Low d f) (hw : Kills v w k) :
    Low (d-k) (shift v w f) := by
  induction hf generalizing k w with
  | zero d =>
    have h : shift v w (fun _ ↦ 0) = (fun _ ↦ 0) := by ext; simp [shift]
    rw [h]; exact Low.zero _
  | @constant d hd c =>
    by_cases hk : 0 < k
    · have hz : ∑ i, w i = 0 := by simpa [mon] using hw [] (by simpa using hk)
      have h : shift v w (fun _ ↦ c) = (fun _ ↦ 0) := by
        funext x
        simp [shift, ← sum_mul, hz]
      rw [h]; exact Low.zero _
    · exact Low.constant (by omega) _
  | @add d f g _ _ h1 h2 =>
    have he : shift v w (fun x ↦ f x + g x) = fun x ↦ shift v w f x + shift v w g x := by
      funext x; simp only [shift, mul_add, sum_add_distrib]
    rw [he]; exact (h1 hw).add (h2 hw)
  | @step d f i h ih =>
    let w' : ι → ZMod p := fun j ↦ w j * (v j i)
    have hw' : Kills v w' (k-1) := by
      intro l hl
      have lt : ((i :: l).length : ℤ) < k := by simp; omega
      simpa only [mon,List.map_cons,List.prod_cons,w',mul_assoc] using hw (i :: l) lt
    have he : shift v w (fun x ↦ x i * f x) =
        fun x ↦ x i * shift v w f x + shift v w' f x := by
      funext x
      simp only [shift, Pi.add_apply, mul_sum, ← sum_add_distrib, w']
      exact sum_congr rfl fun j _ ↦ by ring
    rw [he,show d+1-k=d-k+1 by omega]
    exact ((ih hw).step i).add (by rw [show d-k+1=d-(k-1) by omega]; exact ih hw')


def spike (x : Space p r) : ZMod p := ∏ i, (1 - x i ^ (p-1))

theorem low_var (i : Fin r) (t : ℕ) :
    Low (p := p) (r := r) t (fun x ↦ x i ^ t) := by
  induction t with
  | zero => simp; exact Low.constant (by decide) _
  | succ t ih => simpa only [Nat.cast_succ, pow_succ'] using ih.step i

theorem low_spike : Low (p := p) (r := r) ((r : ℤ) * ↑(p-1)) spike := by
  have term (i : Fin r) : Low (p := p) (r := r) ↑(p-1) (fun x ↦ 1 - x i ^ (p-1)) := by
    have h := low_mul (Low.constant (show (0:ℤ) ≤ 0 from le_rfl) (-1 : ZMod p))
        (low_var (p := p) i (p-1))
    simp only [zero_add, neg_one_mul] at h
    simp only [sub_eq_add_neg]
    exact (Low.constant (by omega) 1).add h
  have aux (s : Finset (Fin r)) : Low ((s.card : ℤ)* ↑(p-1))
      (fun x : Space p r ↦ ∏ i ∈ s, (1 - x i ^ (p-1))) := by
    induction s using Finset.induction_on with
    | empty => simp; exact Low.constant (by decide) _
    | @insert i s hi ih =>
      simp only [prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
        add_mul,one_mul]
      rw [add_comm]
      exact low_mul (term i) ih
  simpa [spike] using aux univ

theorem low_iterate {v : ι → Space p r} {w : ι → ZMod p}
    (hw : Kills v w r) (k : ℕ) :
    Low ((r : ℤ) * ↑(p-1) - ↑k * r) ((shift v w)^[k] spike) := by
  induction k with
  | zero => simpa using (low_spike (p := p) (r := r))
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    convert degree_drop ih hw using 1
    push_cast; ring

theorem expand (v : ι → Space p r) (w : ι → ZMod p) (k : ℕ) (x : Space p r) :
    (shift v w)^[k] spike x =
    ∑ t : Fin k → ι, (∏ j, w (t j)) * spike (x + ∑ j, v (t j)) := by
  classical
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',shift,← (Fin.consEquiv (fun _ : Fin (k+1) ↦ ι)).sum_comp,
        Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [ih,mul_sum]
    apply sum_congr rfl
    intro t _
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ, add_assoc, mul_assoc]

variable [Fact p.Prime]

theorem spike_zero : spike (0 : Space p r) = 1 := by
  have h : p-1 ≠ 0 := (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt).ne'
  simp [spike, zero_pow h]

theorem spike_off {x : Space p r} (h : x ≠ 0) : spike x = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ i) (by simp [ZMod.pow_card_sub_one_eq_one
    (show x i ≠ 0 from hi)])

theorem diag {v : ι → Space p r} (hv : EmptySimplexPacking.Hollow p v)
    (w : ι → ZMod p) (i : ι) : (shift v w)^[p-1] spike (v i) = w i ^ (p-1) := by
  classical
  have force (k : ℕ) (h : k+1=p) (t : Fin k → ι) (hz : v i + ∑ j, v (t j) = 0) :
      t = fun _ ↦ i := by
    have hv' : EmptySimplexPacking.Hollow (k+1) v := by rw [h]; exact hv
    have hs : ∑ j, v ((Fin.cons i t : Fin (k+1) → ι) j) = 0 := by
      simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] using hz
    funext j
    simpa only [Fin.cons_zero, Fin.cons_succ] using hv' (Fin.cons i t) hs j.succ 0
  rw [expand, sum_eq_single (fun _ ↦ i)]
  · have h0 : v i + (p-1) • v i = 0 := by
      rw [← succ_nsmul', Nat.sub_add_cancel (Fact.out : p.Prime).pos]
      funext j
      simp [nsmul_eq_mul]
    simp only [Finset.sum_const, Finset.prod_const,card_univ,Fintype.card_fin,h0,spike_zero,mul_one]
  · intro t _ ne
    rw [spike_off (fun hz ↦ ne (force _ (Nat.sub_add_cancel (Fact.out : p.Prime).pos) t hz)),
      mul_zero]
  · simp


/-- Monomials of degree at most r−1, padded with the unit. -/
abbrev Tests (r : ℕ) := Sym (Option (Fin r)) (r-1)

def evalTest (l : Tests r) (x : Space p r) : ZMod p :=
  (l.val.map (fun i ↦ Option.elim i 1 x)).prod

def padded (l : List (Fin r)) (h : l.length < r) : Tests r :=
  ⟨(↑(l.map some) : Multiset (Option (Fin r))) +
    Multiset.replicate (r-1-l.length) none, by simp; omega⟩

theorem eval_padded (l : List (Fin r)) (h : l.length < r) (x : Space p r) :
    evalTest (padded l h) x = mon l x := by
  simp [evalTest,padded,mon,List.map_map,Function.comp_def]

/-- Evaluation on short monomials, together with one fixed coefficient,
    determines every weighting of a hollow family. -/
theorem moment_injection {v : ι → Space p r} (hv : EmptySimplexPacking.Hollow p v)
    (i₀ : ι) :
    Function.Injective (fun w : ι → ZMod p ↦
      (w i₀, fun l : Tests r ↦ ∑ i, w i * evalTest l (v i))) := by
  intro w w' hh
  have h₀ : w i₀ = w' i₀ := congrArg Prod.fst hh
  have kill : Kills v (w - w') (r : ℤ) := by
    intro l hl
    have hlt : l.length < r := by omega
    have he := congrFun (congrArg Prod.snd hh) (padded l hlt)
    simp only [eval_padded] at he
    simp only [Pi.sub_apply,sub_mul,sum_sub_distrib, he, sub_self]
  have hd := low_iterate kill (p-1)
  have hle : (r:ℤ) * ↑(p-1) - ↑(p-1) * (r:ℤ) ≤ 0 := by rw [mul_comm]; omega
  funext i
  have e := (low_const hd hle (v i) (v i₀)).1
  rw [diag hv, diag hv, Pi.sub_apply, Pi.sub_apply, h₀, sub_self, zero_pow
      (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt).ne'] at e
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero e)

theorem weak_bound {v : ι → Space p r} (hv : EmptySimplexPacking.Hollow p v) :
    Fintype.card ι ≤ 4^r := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl he => simp
  | inr hn =>
    obtain ⟨i⟩ := hn
    by_cases hr : r = 0
    · subst r
      have inj := EmptySimplexPacking.hollow_injective (Fact.out : p.Prime).two_le
        (fun x : Space p 0 ↦ by funext j; exact Fin.elim0 j) hv
      simpa [Space,Fintype.card_fun] using Fintype.card_le_of_injective v inj
    have le := Fintype.card_le_of_injective _ (moment_injection hv i)
    simp only [Fintype.card_fun,Fintype.card_prod,ZMod.card,← pow_succ'] at le
    have l := (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp le
    refine l.trans ?_
    unfold Tests
    rw [Sym.card_sym_eq_choose,Fintype.card_option,Fintype.card_fin]
    let k := r + 1 + (r-1) - 1
    have cp := Nat.choose_le_two_pow k (r-1)
    have hpos : 0 < 2^k := by exact Nat.pow_pos (by decide)
    have h4 : 4^r = 2^k * 2 := by
      rw [← pow_succ, show k+1=2*r by dsimp [k]; omega, pow_mul]
      rfl
    rw [h4]
    change k.choose (r-1) + 1 ≤ _
    omega

assert_kernel_only degree_drop
assert_kernel_only low_spike
assert_kernel_only diag
assert_kernel_only moment_injection
assert_kernel_only weak_bound

end EmptySimplex.Contraction
