import TetraStereo.Combinatorics.EmptySimplexGeneratorsMax
import TetraStereo.Combinatorics.EmptySimplexLimit
import TetraStereo.Combinatorics.EmptySimplexRank
import TetraStereo.Combinatorics.EmptySimplexUpper
import TetraStereo.Combinatorics.EmptySimplexArc
import TetraStereo.Combinatorics.EmptySimplexLower

/-!
# Cyclicity rank of a lattice simplex

A maximum consists of a uniform bound on generating lengths and an
actual quotient attaining that bound. The quotient may have any exponent.
-/
namespace EmptySimplex
open Finset
variable {n a p t s : ℕ}

def Generated (S : Simplex n) (t : ℕ) : Prop :=
  ∃ f : Fin t → S.H, AddSubgroup.closure (Set.range f) = ⊤

def Maximum (n a t : ℕ) : Prop :=
  (∀ S : Simplex n, Clear S a → Generated S t) ∧
  ∃ S : Simplex n, Clear S a ∧ IsLeast {r | Generated S r} t

theorem maximum_iff :
    Maximum n a t ↔ (∀ q : ℕ, q.Prime → ∀ r, Possible n a q r → r ≤ t) ∧
      ∃ q : ℕ, q.Prime ∧ Possible n a q t := by
  constructor
  · rintro ⟨all, S, hs, ht⟩
    constructor
    · rintro q hq r ⟨T,h,g,hg,hm⟩
      exact (EmptySimplexGenerators.generators_iff T.H t).mp (all T h) q hq r
        (g.codRestrict T.H hm) (fun _ _ e ↦ hg (congrArg Subtype.val e))
    · obtain ⟨b,hb,⟨q,hq,g,hg⟩,-⟩ := EmptySimplexGenerators.attained S.H
      have he : t = b := ht.unique hb
      subst b
      exact ⟨q,hq,S,hs,S.H.subtype.comp g, fun _ _ e ↦ hg (Subtype.ext e),
        fun z ↦ (g z).property⟩
  · rintro ⟨bound,q,hq,S,hs,g,hg,hm⟩
    have all (T : Simplex n) (h : Clear T a) : Generated T t := by
      apply (EmptySimplexGenerators.generators_iff T.H t).mpr
      intro l hl r f hf
      exact bound l hl r ⟨T,h,T.H.subtype.comp f,fun _ _ e ↦ hf (Subtype.ext e),
        fun z ↦ (f z).property⟩
    refine ⟨all,S,hs,all S hs,?_⟩
    exact fun {r} hr ↦ (EmptySimplexGenerators.generators_iff S.H r).mp hr q hq t
      (g.codRestrict S.H hm) (fun _ _ e ↦ hg (congrArg Subtype.val e))

theorem ordinary (d : ℕ) : Maximum (d+1) 2 (maximumRank d) := by
  exact maximum_iff.mpr ⟨fun _ hq _ h ↦ @maximal _ _ _ ⟨hq⟩ h, attains d⟩

theorem sharp_even [Fact p.Prime] (ha : 2 ≤ a) :
    (∃ S : Simplex (2*a+2), Clear S a ∧ Plane S p) ↔ a ≤ p := by
  rw [plane_iff_code (by omega)]
  exact ⟨fun ⟨G,h,_⟩ ↦ EmptySimplexUpper.even_bound G rfl h, EmptySimplexLower.even ha⟩

theorem sharp_odd [Fact p.Prime] (ha : 2 ≤ a) :
    (∃ S : Simplex (2*a+3), Clear S a ∧ Plane S p) ↔ a ≤ p+1 := by
  rw [plane_iff_code (by omega)]
  exact ⟨fun ⟨G,h,_⟩ ↦ EmptySimplexUpper.odd_bound G rfl h, EmptySimplexLower.odd ha⟩

theorem rank_cap [Fact p.Prime] (ha : 2 ≤ a) (hn : n = 2*a+s)
    (hs : 3*s^2 ≤ n) (h : Possible n a p t) : t ≤ s/2+1 := by
  obtain ⟨S,hc,f,hf,hm⟩ := h
  have hq := EmptySimplexRank.cardinal_bound (descend f (vector_exp (p := p))) ha hn hs
    (fun _ hx ↦ descend_high hc f vector_exp hf hm hx)
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  apply (Nat.pow_le_pow_iff_right hp).mp
  simpa [Vec, Fintype.card_fun, ZMod.card] using hq

theorem arc_possible (h : EmptySimplexArc.Realized p n a t) : Possible n a p t := by
  obtain ⟨S,hc,_,_,f,hf,_,hm⟩ := h
  exact ⟨S,hc,f,hf,hm⟩

/-- For every nonnegative slack a line of order two suffices for rank one. -/
theorem line_possible (ha : 2 ≤ a) (s : ℕ) : Possible (2*a+s) a 2 1 := by
  rw [two_mul]
  let f : Vec 2 1 →+ Vec 2 (a+a+s) :=
    { toFun := fun z ↦ Fin.append (fun _ : Fin (a+a) ↦ z 0) (fun _ : Fin s ↦ 0)
      map_zero' := by
        funext i
        cases i using Fin.addCases <;> simp
      map_add' := by
        intro x y
        funext i
        cases i using Fin.addCases <;> simp }
  have deg (z : Vec 2 1) : ∑ i, f z i = 0 := by
    rw [Fin.sum_univ_add]
    simp [f, ← two_nsmul, nsmul_eq_mul, show (2 : ZMod 2) = 0 by decide]
  have inj : Function.Injective f := by
    intro z w h
    funext j
    have he := congrFun h (Fin.castAdd s (⟨0,by omega⟩ : Fin (a+a)))
    rw [Subsingleton.elim j (0 : Fin 1)]
    simpa only [f,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Fin.append_left] using he
  let S : Simplex (a+a+s) :=
    { D := 2
      pos := by decide
      H := f.range
      degree := by rintro _ ⟨z,rfl⟩; exact deg z }
  refine ⟨S,(clear_iff S a).mpr ?_,f,inj,fun z ↦ ⟨z,rfl⟩⟩
  rintro _ ⟨z,rfl⟩ hn
  have h : z 0 ≠ 0 := by
    intro h0
    have he : z = 0 := by
      funext j
      rw [Subsingleton.elim j (0 : Fin 1)]
      exact h0
    exact hn (he ▸ f.map_zero)
  have hv : (z 0).val = 1 := by
    have h0 := mt (ZMod.val_eq_zero _).mp h
    have h1 := (z 0).val_lt
    omega
  change a*2 ≤ ∑ i, (f z i).val
  rw [Fin.sum_univ_add]
  simp [f,hv, Nat.mul_two]

theorem high_attained (ha : 2 ≤ a) (s : ℕ) :
    ∃ p : ℕ, p.Prime ∧ Possible (2*a+s) a p (s/2+1) := by
  by_cases hz : s/2 = 0
  · rw [hz]
    exact ⟨2,Nat.prime_two,line_possible ha s⟩
  obtain ⟨p,hp,hq⟩ := Nat.exists_infinite_primes (a+s/2)
  letI := Fact.mk hq
  refine ⟨p,hq,?_⟩
  rcases Nat.mod_two_eq_zero_or_one s with he|he
  · rw [show 2*a+s = 2*(a+s/2) by omega]
    exact arc_possible (EmptySimplexArc.even ha (by omega) (by omega))
  · rw [show 2*a+s = 2*(a+s/2)+1 by omega]
    exact arc_possible (EmptySimplexArc.odd ha (by omega) (by omega))

theorem high_dilations (ha : 2 ≤ a) (hs : 3*s^2 ≤ 2*a+s) :
    Maximum (2*a+s) a (s/2+1) := by
  apply maximum_iff.mpr
  refine ⟨?_, high_attained ha s⟩
  intro p hp t h
  letI := Fact.mk hp
  exact rank_cap ha rfl hs h

theorem short (S : Simplex n) (h : Clear S a) (hn : n < 2*a) : S.H = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  change x = 0
  by_contra hne
  have h1 := (clear_iff S a).mp h x hx hne
  have h2 := (clear_iff S a).mp h (-x) (S.H.neg_mem hx) (neg_ne_zero.mpr hne)
  have hb : (∑ i, (x i).val) + (∑ i, ((-x) i).val) ≤ n * S.D := by
    rw [← sum_add_distrib]
    calc
      _ ≤ ∑ _ : Fin n, S.D := by
        apply sum_le_sum
        intro i _
        rw [Pi.neg_apply, ZMod.neg_val]
        have := (x i).val_lt
        split <;> omega
      _ = _ := by simp
  have ht := Nat.mul_lt_mul_of_pos_right hn S.pos
  rw [two_mul,add_mul] at ht
  omega

assert_kernel_only high_dilations
assert_kernel_only short
assert_kernel_only ordinary
assert_kernel_only sharp_even
assert_kernel_only sharp_odd
assert_kernel_only rank_cap

end EmptySimplex
