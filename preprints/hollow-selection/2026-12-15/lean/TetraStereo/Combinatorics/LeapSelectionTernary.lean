import TetraStereo.Combinatorics.EmptySimplexContraction

/-! # Ternary strict-growth bound from contractions

Record a binary weight's low moments and the coefficients of the square
of its difference from a common representative in that moment fiber.
The two records determine the weight at each point. All coefficients are
taken in the ternary field and all monomials are reduced using x³ = x.
-/
namespace EmptySimplex.Leap.Ternary

open Finset EmptySimplex.Contraction EmptySimplexPacking
open scoped Classical

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
variable {r d : ℕ} {ι : Type} [Fintype ι]

abbrev V := ZMod 3
abbrev Digits (r : ℕ) := Fin r → Fin 3

def deg (e : Digits r) := ∑ i, (e i).val
def ev (e : Digits r) (x : Space 3 r) : V := ∏ i, (x i) ^ (e i).val
abbrev Small (r d : ℕ) := {e : Digits r // deg e ≤ d}

def bump (i : Fin 3) : Fin 3 :=
  if i = 0 then 1 else if i = 1 then 2 else 1

theorem bump_le : ∀ i : Fin 3, (bump i).val ≤ i.val + 1 := by decide +kernel

theorem bump_eval : ∀ (z : V) (i : Fin 3), z ^ (bump i).val = z * z ^ i.val := by
  decide +kernel

theorem reduced (l : List (Fin r)) :
    ∃ e : Digits r, deg e ≤ l.length ∧ ∀ x : Space 3 r, mon l x = ev e x := by
  induction l with
  | nil =>
    refine ⟨fun _ ↦ 0,by simp [deg],?_⟩
    intro x
    simp [mon,ev]
  | cons i l ih =>
    obtain ⟨e,h,he⟩ := ih
    let e' : Digits r := Function.update e i (bump (e i))
    have hi : e' i = bump (e i) := by simp [e']
    have hj (j : Fin r) (h : j ∈ univ.erase i) : e' j = e j :=
      Function.update_of_ne (mem_erase.mp h).1 _ _
    refine ⟨e',?_,?_⟩
    · have hsum : ∑ j ∈ univ.erase i, (e' j).val = ∑ j ∈ univ.erase i, (e j).val :=
        sum_congr rfl fun j h ↦ congrArg Fin.val (hj j h)
      unfold deg at h ⊢
      rw [← add_sum_erase _ _ (mem_univ i),hsum,hi]
      rw [← add_sum_erase _ _ (mem_univ i)] at h
      have := bump_le (e i)
      rw [List.length_cons]
      omega
    · intro x
      have hprod : ∏ j ∈ univ.erase i, x j ^ (e' j).val = ∏ j ∈ univ.erase i, x j ^ (e j).val :=
        prod_congr rfl fun j h ↦ by rw [hj j h]
      change x i * mon l x = ev e' x
      rw [he]
      unfold ev
      rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j ↦ x j ^ (e' j).val)
        (mem_univ i),hprod,hi,bump_eval,mul_assoc]

theorem coefficients {k : ℤ} {f : Space 3 r → V} (hf : Low k f)
    (l : List (Fin r)) (h : k + l.length ≤ (d : ℤ)) :
    ∃ c : Small r d → V, ∀ x : Space 3 r,
      mon l x * f x = ∑ e, c e * ev e.val x := by
  induction hf generalizing l with
  | zero k => exact ⟨fun _ ↦ 0,by simp⟩
  | constant hk b =>
    obtain ⟨e,he,hev⟩ := reduced l
    let i : Small r d := ⟨e,by omega⟩
    refine ⟨fun j ↦ if i = j then b else 0,?_⟩
    intro x
    simp [hev,i,mul_comm]
  | add _ _ hf hg =>
    obtain ⟨a,ha⟩ := hf l h
    obtain ⟨b,hb⟩ := hg l h
    exact ⟨a+b,fun x ↦ by simp only [Pi.add_apply,add_mul,sum_add_distrib,mul_add,ha,hb]⟩
  | @step k g i _ ih =>
    obtain ⟨a,ha⟩ := ih (i :: l) (by simp; omega)
    refine ⟨a,?_⟩
    intro x
    rw [← ha]
    change mon l x * (x i * g x) = x i * mon l x * g x
    rw [← mul_assoc,mul_comm (mon l x)]

def bit (b : Bool) : V := if b then 1 else 0

def moments (v : ι → Space 3 r) (d : ℕ) (b : ι → Bool) (e : Small r d) : V :=
  ∑ i, bit (b i) * ev e.val (v i)

theorem differences_kill (v : ι → Space 3 r) {b b' : ι → Bool}
    (h : moments v d b = moments v d b') :
    Kills v ((bit ∘ b) - (bit ∘ b')) (d : ℤ) := by
  intro l hl
  obtain ⟨e,he,hev⟩ := reduced l
  have hh := congrFun h ⟨e,by omega⟩
  simp only [moments] at hh
  simp only [Pi.sub_apply,Function.comp_apply,sub_mul,sum_sub_distrib,hev,hh,sub_self]

theorem square_coefficients (v : ι → Space 3 r) (hv : Hollow 3 v) (hd : 2*r ≤ 3*d)
    {b b' : ι → Bool} (h : moments v d b = moments v d b') :
    ∃ c : Small r d → V, ∀ i : ι,
      (bit (b i) - bit (b' i))^2 = ∑ e, c e * ev e.val (v i) := by
  let w := (bit ∘ b) - (bit ∘ b')
  have hw : Kills v w (d : ℤ) := differences_kill v h
  have low := degree_drop (degree_drop (low_spike (p := 3) (r := r)) hw) hw
  obtain ⟨c,hc⟩ := coefficients (d := d) low [] (by simp; omega)
  refine ⟨c,?_⟩
  intro i
  have hu := hc (v i)
  have hdg : shift v w (shift v w spike) (v i) = w i ^ 2 := diag hv w i
  simpa only [mon,List.map_nil,List.prod_nil,one_mul,hdg,w,Pi.sub_apply,
    Function.comp_apply] using hu

theorem binary_recovery : ∀ a b c : Bool,
    (bit a - bit c)^2 = (bit b - bit c)^2 → a = b := by decide +kernel

theorem bound {v : ι → Space 3 r} (hv : Hollow 3 v) (hd : 2*r ≤ 3*d) :
    Fintype.card ι ≤ 4 * Fintype.card (Small r d) := by
  let m := moments v d
  have hrep (b : ι → Bool) : ∃ w : ι → Bool, m w = m b := ⟨b,rfl⟩
  let rep (u : Small r d → V) : ι → Bool :=
    if h : ∃ w, m w = u then Classical.choose h else fun _ ↦ false
  have he (b : ι → Bool) : m b = m (rep (m b)) := by
    unfold rep
    rw [dif_pos (hrep b)]
    exact (Classical.choose_spec (hrep b)).symm
  choose c hc using fun b ↦ square_coefficients v hv hd (he b)
  have inj : Function.Injective (fun b ↦ (m b,c b)) := by
    intro b b' h
    have hm : m b = m b' := congrArg Prod.fst h
    have hcc : c b = c b' := congrArg Prod.snd h
    funext i
    have hh := hc b i
    rw [hm,hcc] at hh
    exact binary_recovery _ _ _ (hh.trans (hc b' i).symm)
  have le := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_bool,V,ZMod.card] at le
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  refine le.trans ?_
  rw [← mul_pow,pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

theorem weight_total (k : ℕ) :
    (∑ e : Digits k, ∏ i, (2 : ℕ) ^ (2 - (e i).val)) = 7 ^ k := by
  have h : (∑ j : Fin 3, (2 : ℕ) ^ (2 - j.val)) = 7 := by decide +kernel
  rw [← Fintype.prod_sum (fun _ : Fin k ↦ fun j : Fin 3 ↦ (2 : ℕ) ^ (2-j.val))]
  simp only [h,prod_const,card_univ,Fintype.card_fin]

theorem weight_le {l : ℕ} (e : Digits (3*l)) (h : deg e ≤ 2*l) :
    16^l ≤ ∏ i, (2 : ℕ) ^ (2 - (e i).val) := by
  have he : (∑ i, (2 - (e i).val)) + deg e = 2 * (3*l) := by
    unfold deg
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ : Fin (3*l), 2 := sum_congr rfl fun i _ ↦ by have := (e i).isLt; omega
      _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm]
  rw [prod_pow_eq_pow_sum,show 16 = (2 : ℕ)^4 from rfl,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem small_card (l : ℕ) :
    Fintype.card (Small (3*l) (2*l)) * 16^l ≤ 343^l := by
  let S := univ.filter (fun e : Digits (3*l) ↦ deg e ≤ 2*l)
  have hs : Fintype.card (Small (3*l) (2*l)) = S.card := Fintype.card_subtype _
  calc
    _ = ∑ _e ∈ S, 16^l := by rw [sum_const,smul_eq_mul,hs]
    _ ≤ ∑ e ∈ S, ∏ i, (2 : ℕ) ^ (2 - (e i).val) :=
      sum_le_sum fun e he ↦ weight_le e (mem_filter.mp he).2
    _ ≤ ∑ e : Digits (3*l), ∏ i, (2 : ℕ) ^ (2 - (e i).val) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ Nat.zero_le _)
    _ = _ := by rw [weight_total,pow_mul]; rfl

theorem ternary_bound {l : ℕ} {v : ι → Space 3 (3*l)} (hv : Hollow 3 v) :
    Fintype.card ι * 16^l ≤ 4 * 343^l := by
  have h := bound (d := 2*l) hv (by omega)
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (small_card l)

assert_kernel_only ternary_bound
assert_kernel_only reduced
assert_kernel_only square_coefficients
assert_kernel_only bound

end EmptySimplex.Leap.Ternary
