import TetraStereo.Combinatorics.ZakharovSixLower
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

/-!
# Orbit counts under independent sign changes

Masks record the coordinates missing from a sign orbit. At any fixed
set of missing coordinates two different one-step extensions exhaust
the remaining masks containing that set. This is the combinatorial
content of the two-orbit rule in the sign-change argument.
-/

namespace Zakharov.Six.Signs
open Finset
variable {α : Type} [DecidableEq α]

def layer (F : Finset (Finset α)) (k : ℕ) := F.filter (fun M => M.card = k)
def star (F : Finset (Finset α)) (S : Finset α) := F.filter (fun M => S ⊆ M)
def through (F : Finset (Finset α)) (v : α) := F.filter (fun M => v ∈ M)
def mass (d : ℕ) (F : Finset (Finset α)) := ∑ M ∈ F, 2 ^ (d - M.card)

structure Rules (V : Finset α) (F : Finset (Finset α)) : Prop where
  inside : ∀ M ∈ F, M ⊆ V
  anti : ∀ M ∈ F, ∀ N ∈ F, M ⊆ N → M = N
  pair : ∀ S : Finset α, 2 ≤ (star (layer F (S.card+1)) S).card → (star F S).card ≤ 2

variable {V : Finset α} {F : Finset (Finset α)}

theorem Rules.sub (h : Rules V F) {W : Finset α} {G : Finset (Finset α)}
    (hg : G ⊆ F) (hw : ∀ M ∈ G, M ⊆ W) : Rules W G := by
  refine ⟨hw, fun M hM N hN => h.anti M (hg hM) N (hg hN), ?_⟩
  intro S hs
  refine le_trans (card_le_card (show star G S ⊆ star F S from
    filter_subset_filter _ hg)) (h.pair S ?_)
  exact le_trans hs (card_le_card (filter_subset_filter _ (filter_subset_filter _ hg)))

theorem Rules.next (h : Rules V F) (S : Finset α) :
    (star (layer F (S.card+1)) S).card ≤ 2 := by
  by_contra! hn
  have := h.pair S hn.le
  exact hn.not_ge (le_trans (card_le_card (filter_subset_filter _ (filter_subset _ F))) this)

theorem incidence (G : Finset (Finset α)) (inside : ∀ M ∈ G, M ⊆ V) (w : Finset α → ℕ) :
    (∑ v ∈ V, ∑ M ∈ through G v, w M) = ∑ M ∈ G, M.card * w M := by
  simp only [through, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro M hM
  rw [← sum_filter, show V.filter (fun v => v ∈ M) = M by
    ext v
    exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨inside M hM h,h⟩⟩]
  simp

theorem inc_layer (h : Rules V F) (k : ℕ) :
    ∑ v ∈ V, (through (layer F k) v).card = k * (layer F k).card := by
  have q := incidence (V := V) (layer F k) (fun M hM => h.inside M (mem_filter.mp hM).1)
    (fun _ => 1)
  simp only [sum_const, smul_eq_mul, mul_one] at q
  rw [q]
  calc
    _ = ∑ _M ∈ layer F k, k := sum_congr rfl fun _ hM => (mem_filter.mp hM).2
    _ = _ := by simp [Nat.mul_comm]

theorem deg_two (h : Rules V F) (v : α) : (through (layer F 2) v).card ≤ 2 := by
  simpa [star, through] using h.next {v}

theorem triple_at (h : Rules V F) (hd : V.card = 5) (v : α) (hv : v ∈ V) :
    (through (layer F 3) v).card ≤ 4 := by
  let T := through (layer F 3) v
  have ht (M) (hm : M ∈ T) : M ⊆ V := h.inside M (mem_filter.mp (mem_filter.mp hm).1).1
  have hd' : ∀ x ∈ V, (through T x).card ≤ if x = v then T.card else 2 := by
    intro x _
    split
    · exact card_le_card (filter_subset _ _)
    next hx =>
      have h1 := h.next {x,v}
      simp [star, T, through, hx, filter_filter, insert_subset_iff, and_comm] at h1 ⊢
      exact h1
  have eq := incidence T ht (fun _ => 1)
  simp only [sum_const, smul_eq_mul, mul_one] at eq
  have eq' : ∑ M ∈ T, M.card = T.card * 3 := by
    calc
      _ = ∑ _M ∈ T, 3 := sum_congr rfl fun _ hM => (mem_filter.mp (mem_filter.mp hM).1).2
      _ = _ := by simp
  have bound := sum_le_sum hd'
  rw [eq, eq', ← add_sum_erase V _ hv] at bound
  have he : ∑ x ∈ V.erase v, (if x = v then T.card else 2) = (V.erase v).card * 2 := by
    calc
      _ = ∑ _x ∈ V.erase v, 2 := sum_congr rfl fun _ hx => if_neg (mem_erase.mp hx).1
      _ = _ := by simp
  rw [if_pos rfl, he, card_erase_of_mem hv, hd] at bound
  change T.card ≤ 4
  omega

theorem triple_cap (h : Rules V F) (hd : V.card = 5) : (layer F 3).card ≤ 6 := by
  have hp := sum_le_sum (s := V) (triple_at h hd)
  rw [inc_layer h 3, sum_const, smul_eq_mul, hd] at hp
  omega

theorem through_two (h : Rules V F) {v : α} (d : 2 ≤ (through (layer F 2) v).card) :
    through F v = through (layer F 2) v := by
  have hh : (through F v).card ≤ 2 := by
    simpa [star, through] using h.pair {v} (by simpa [star, through] using d)
  exact (eq_of_subset_of_card_le (filter_subset_filter _ (filter_subset _ F)) (hh.trans d)).symm

theorem small_deg (h : Rules V F) {M : Finset α} (hm : M ∈ F) (hs : 3 ≤ M.card)
    {v : α} (hv : v ∈ M) : (through (layer F 2) v).card ≤ 1 := by
  by_contra! hn
  have hvm : M ∈ through F v := mem_filter.mpr ⟨hm,hv⟩
  rw [through_two h hn] at hvm
  have := (mem_filter.mp (mem_filter.mp hvm).1).2
  omega

theorem meet_cut (h : Rules V F) {M : Finset α} (hm : M ∈ F) (hs : 3 ≤ M.card) :
    (layer F 2).card ≤ ∑ v ∈ V \ M, (through (layer F 2) v).card := by
  let E := layer F 2
  have le : E ⊆ (V \ M).biUnion (through E) := by
    intro e he
    obtain ⟨hf,hn⟩ := mem_filter.mp he
    have notsub : ¬ e ⊆ M := by
      intro sub
      have eq := h.anti e hf M hm sub
      simp [eq] at hn
      omega
    obtain ⟨v,he',hm'⟩ := not_subset.mp notsub
    exact mem_biUnion.mpr ⟨v,mem_sdiff.mpr ⟨h.inside e hf he',hm'⟩,mem_filter.mpr ⟨he,he'⟩⟩
  exact (card_le_card le).trans card_biUnion_le

theorem star_deg_at (h : Rules V F) {M : Finset α} (hm : M ∈ F) (hs : 3 ≤ M.card)
    (hd : V.card = 5) : 2*(layer F 2).card ≤ 10-M.card := by
  let f := fun v => (through (layer F 2) v).card
  have sub := h.inside M hm
  have b1 := sum_le_sum (s := M) (fun _ hv => small_deg h hm hs hv)
  have b2 := sum_le_sum (s := V \ M) (fun v _ => deg_two h v)
  rw [sum_const, smul_eq_mul] at b1
  rw [sum_const, smul_eq_mul, card_sdiff_of_subset sub, hd] at b2
  have he := sum_sdiff sub (f := f)
  unfold f at he
  rw [inc_layer h 2] at he
  · have := card_le_card sub; omega

theorem triples_two_edges (h : Rules V F) (hd : V.card = 5)
    (hm : (layer F 2).card = 2) : (layer F 3).card ≤ 4 := by
  by_cases h2 : ∃ v ∈ V, 2 ≤ (through (layer F 2) v).card
  · obtain ⟨v,hv,d⟩ := h2
    have sub : layer F 3 ⊆ (V.erase v).powersetCard 3 := by
      intro M hM
      obtain ⟨hM',card⟩ := mem_filter.mp hM
      refine mem_powersetCard.mpr ⟨fun x hx => mem_erase.mpr ⟨?_, h.inside M hM' hx⟩,card⟩
      intro eq
      subst x
      have := small_deg h hM' card.ge hx
      omega
    refine (card_le_card sub).trans ?_
    rw [card_powersetCard,card_erase_of_mem hv,hd]
    decide
  push_neg at h2
  obtain ⟨v,hv,d⟩ : ∃ v ∈ V, (through (layer F 2) v).card = 0 := by
    by_contra! hn
    have hh := sum_le_sum (s := V) (fun v hV => (show 1 ≤ _ from Nat.pos_of_ne_zero (hn v hV)))
    rw [sum_const, smul_eq_mul, hd, inc_layer h 2, hm] at hh
    omega
  refine le_trans (card_le_card ?_) (triple_at h hd v hv)
  intro M hM
  refine mem_filter.mpr ⟨hM, ?_⟩
  obtain ⟨hM',c⟩ := mem_filter.mp hM
  by_contra hv'
  have hs := h.inside M hM'
  have le := meet_cut h hM' c.ge
  have hsub : v ∈ V \ M := mem_sdiff.mpr ⟨hv,hv'⟩
  rw [← add_sum_erase _ _ hsub, d] at le
  have bd := sum_le_sum (s := (V \ M).erase v) (fun x hx =>
    Nat.le_of_lt_succ (h2 x (mem_sdiff.mp (mem_erase.mp hx).2).1))
  rw [sum_const, smul_eq_mul, card_erase_of_mem hsub, card_sdiff_of_subset hs, hd, c] at bd
  omega

theorem triples_three_edges (h : Rules V F) (hd : V.card = 5)
    (hm : (layer F 2).card = 3) : (layer F 3).card ≤ 2 := by
  obtain ⟨v,hv,d⟩ : ∃ v ∈ V, 2 ≤ (through (layer F 2) v).card := by
    by_contra! hn
    have hh := sum_le_sum (s := V) (fun v hV => Nat.le_of_lt_succ (hn v hV))
    rw [sum_const, smul_eq_mul, hd, inc_layer h 2, hm] at hh
    omega
  have nsub : ¬layer F 2 ⊆ through (layer F 2) v := by
    intro h'
    have := card_le_card h'
    have := deg_two h v
    omega
  obtain ⟨e,he,he'⟩ := not_subset.mp nsub
  have ev : v ∉ e := fun a => he' (mem_filter.mpr ⟨he,a⟩)
  obtain ⟨ef,c⟩ := mem_filter.mp he
  let f (x : α) := (V.erase v).erase x
  have sub : layer F 3 ⊆ e.image f := by
    intro M hM
    obtain ⟨hf,b⟩ := mem_filter.mp hM
    have vm : v ∉ M := fun hn => (small_deg h hf b.ge hn).not_gt d
    have ns : ¬ e ⊆ M := by
      intro sub
      have := h.anti e ef M hf sub
      have := congrArg Finset.card this
      omega
    obtain ⟨x,hx,hx'⟩ := not_subset.mp ns
    have hxv : x ∈ V.erase v := mem_erase.mpr
      ⟨fun h => ev (h ▸ hx),h.inside e ef hx⟩
    refine mem_image.mpr ⟨x,hx,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
    · exact fun i hi => mem_erase.mpr ⟨fun h => hx' (h ▸ hi),
        mem_erase.mpr ⟨fun h => vm (h ▸ hi),h.inside M hf hi⟩⟩
    · simp [f,card_erase_of_mem hxv,card_erase_of_mem hv,b,hd]
  exact (card_le_card sub).trans (card_image_le.trans c.le)

theorem quad_caps (h : Rules V F) (hd : V.card = 5) {Q : Finset α}
    (hq : Q ∈ layer F 4) :
    (layer F 2).card ≤ 2 ∧ (layer F 3).card ≤ 4 ∧
    ((layer F 2).card = 2 → (layer F 3).card = 0) := by
  obtain ⟨hf,c⟩ := mem_filter.mp hq
  obtain ⟨v,hv⟩ := card_eq_one.mp (show (V \ Q).card = 1 by
    rw [card_sdiff_of_subset (h.inside _ hf),hd,c])
  have aux (k) (hk : k < 4) : layer F k ⊆ through (layer F k) v := by
    intro M hM
    obtain ⟨hm,b⟩ := mem_filter.mp hM
    have ns : ¬ M ⊆ Q := by
      intro sub
      have := congrArg Finset.card (h.anti _ hm _ hf sub)
      omega
    obtain ⟨x,hx,hx'⟩ := not_subset.mp ns
    have hxv : x ∈ V \ Q := mem_sdiff.mpr ⟨h.inside _ hm hx,hx'⟩
    rw [hv,mem_singleton] at hxv
    exact mem_filter.mpr ⟨hM,hxv ▸ hx⟩
  have hvV : v ∈ V := (mem_sdiff.mp (show v ∈ V \ Q by simp [hv])).1
  have dv := card_le_card (aux 2 (by decide))
  refine ⟨dv.trans (deg_two h v),(card_le_card (aux 3 (by decide))).trans
    (triple_at h hd v hvV),fun hd2 => ?_⟩
  rw [hd2] at dv
  by_contra! hn
  obtain ⟨M,hM⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
  have := mem_filter.mp hM
  exact (small_deg h this.1 this.2.ge (mem_filter.mp (aux _ (by decide) hM)).2).not_gt dv

omit [DecidableEq α] in
theorem num_summands (k w : ℕ) : ∑ M ∈ F, (if M.card = k then w else 0) =
    (layer F k).card * w := by
  rw [← sum_filter, sum_const, smul_eq_mul]
  rfl

theorem edges_le (h : Rules V F) : (layer F 2).card ≤ V.card := by
  have b := sum_le_sum (s := V) (fun v _ => deg_two h v)
  rw [inc_layer h 2, sum_const, smul_eq_mul] at b
  omega

theorem coatom_cap (h : Rules V F) {M : Finset α} (hm : M ∈ F)
    {d : ℕ} (hd : V.card = d + 1) (hs : M.card < d) :
    (layer F d).card ≤ M.card := by
  have sub : layer F d ⊆ M.image V.erase := by
    intro Q hQ
    obtain ⟨hf,c⟩ := mem_filter.mp hQ
    have ns : ¬ M ⊆ Q := by
      intro sub
      have := congrArg Finset.card (h.anti _ hm _ hf sub)
      omega
    obtain ⟨x,hx,hx'⟩ := not_subset.mp ns
    refine mem_image.mpr ⟨x,hx,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
    · exact fun i hi => mem_erase.mpr ⟨fun h => hx' (h ▸ hi),h.inside Q hf hi⟩
    · rw [card_erase_of_mem (h.inside _ hm hx),hd,c]
      omega
  exact (card_le_card sub).trans card_image_le

theorem top_mass (h : Rules V F) {M : Finset α} (hm : M ∈ F)
    (ht : V.card ≤ M.card) : mass V.card F = 1 := by
  have eq := eq_of_subset_of_card_le (h.inside M hm) ht
  subst M
  have e : F = {V} := by
    ext N
    rw [mem_singleton]
    exact (show N ∈ F ↔ N = V from
      ⟨fun hn => h.anti _ hn _ hm (h.inside N hn),fun hn => hn.symm ▸ hm⟩)
  simp [mass,e]

theorem residual_five (h : Rules V F) (hd : V.card = 5)
    (hs : ∀ M ∈ F, 2 ≤ M.card) (hm : (layer F 2).card ≤ 4) : mass 5 F ≤ 32 := by
  by_cases ht : ∃ M ∈ F, V.card ≤ M.card
  · obtain ⟨M,hM,c⟩ := ht
    rw [← hd,top_mass h hM c]
    decide
  push_neg at ht
  have sum : mass 5 F = (layer F 2).card * 8 + (layer F 3).card * 4 +
      (layer F 4).card * 2 := by
    unfold mass
    rw [← num_summands, ← num_summands, ← num_summands, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro M hM
    have := hs M hM
    have := ht M hM
    have e : M.card = 2 ∨ M.card = 3 ∨ M.card = 4 := by omega
    rcases e with e|e|e <;> rw [e] <;> decide
  rw [sum]
  by_cases hq : (layer F 4).card = 0
  · have t := triple_cap h hd
    by_cases h2 : (layer F 2).card = 2
    · have := triples_two_edges h hd h2; omega
    by_cases h3 : (layer F 2).card = 3
    · have := triples_three_edges h hd h3; omega
    by_cases ht : (layer F 3).card = 0
    · omega
    obtain ⟨M,hM⟩ := card_pos.mp (Nat.pos_of_ne_zero ht)
    obtain ⟨hf,c⟩ := mem_filter.mp hM
    have := star_deg_at h hf c.ge hd
    omega
  obtain ⟨Q,hQ⟩ := card_pos.mp (Nat.pos_of_ne_zero hq)
  obtain ⟨a,b,c⟩ := quad_caps h hd hQ
  by_cases he : (layer F 2).card = 0
  · have sub : layer F 4 ⊆ V.powersetCard 4 := fun M hM =>
      mem_powersetCard.mpr ⟨h.inside _ (mem_filter.mp hM).1,(mem_filter.mp hM).2⟩
    have h5 : (layer F 4).card ≤ 5 := by
      refine (card_le_card sub).trans ?_
      rw [card_powersetCard, hd]
      decide
    omega
  obtain ⟨M,hM⟩ := card_pos.mp (Nat.pos_of_ne_zero he)
  obtain ⟨hf,card⟩ := mem_filter.mp hM
  have := coatom_cap h hf (d := 4) hd (by omega)
  by_cases h2 : (layer F 2).card = 2
  · have := c h2; omega
  omega

/-- Charge eight per incident edge. Two such charges at one vertex force
exactly two orbits there and hence free the extra eight units of budget. -/
theorem six_no_singleton (h : Rules V F) (hd : V.card = 6)
    (hs : ∀ M ∈ F, 2 ≤ M.card)
    (cut : ∀ v ∈ V, mass 6 (through F v) ≤ 40) : mass 6 F ≤ 96 := by
  have localBound (v) (hv : v ∈ V) :
      mass 6 (through F v) + (through (layer F 2) v).card * 8 ≤ 48 := by
    by_cases c : 2 ≤ (through (layer F 2) v).card
    · have de := deg_two h v
      rw [through_two h c]
      have wt : mass 6 (through (layer F 2) v) = (through (layer F 2) v).card * 16 := by
        unfold mass
        rw [← smul_eq_mul, ← sum_const]
        refine sum_congr rfl ?_
        intro M hM
        rw [(mem_filter.mp (mem_filter.mp hM).1).2]
        decide
      omega
    have := cut v hv
    omega
  have upper := sum_le_sum localBound
  unfold mass at upper
  rw [sum_add_distrib, incidence F h.inside, ← sum_mul, inc_layer h 2,
      sum_const, smul_eq_mul, hd] at upper
  have lower : ∀ M ∈ F, 3 * (2 ^ (6 - M.card)) ≤ M.card * 2 ^ (6 - M.card) +
      (if M.card = 2 then 16 else 0) := by
    intro M hM
    have := hs M hM
    split
    next e => rw [e]; decide
    next => exact (Nat.mul_le_mul_right _ (show 3 ≤ M.card by omega)).trans (Nat.le_add_right _ _)
  have l := sum_le_sum lower
  rw [← mul_sum, sum_add_distrib, num_summands] at l
  unfold mass
  omega

theorem singleton_cut (h : Rules V F) {z : α} (hz : {z} ∈ F) :
    Rules (V.erase z) (F.erase {z}) := by
  refine h.sub (erase_subset _ _) ?_
  intro M hm v hv
  obtain ⟨ne,hf⟩ := mem_erase.mp hm
  refine mem_erase.mpr ⟨?_,h.inside M hf hv⟩
  intro eq
  subst v
  exact ne (h.anti _ hz _ hf (singleton_subset_iff.mpr hv)).symm

theorem split_mass (h : Rules V F) {z : α} (hz : {z} ∈ F) {d : ℕ} (hd : V.card = d+1) :
    mass (d+1) F = 2^d + 2 * mass d (F.erase {z}) := by
  have k := singleton_cut h hz
  have hv : z ∈ V := h.inside _ hz (mem_singleton_self _)
  unfold mass
  rw [← add_sum_erase _ _ hz,card_singleton,Nat.add_sub_cancel,mul_sum]
  congr 1
  refine sum_congr rfl ?_
  intro M hM
  have le := card_le_card (k.inside _ hM)
  rw [card_erase_of_mem hv,hd] at le
  rw [show d + 1 - M.card = d - M.card + 1 by omega,pow_succ',Nat.mul_comm]

section Amplitudes
variable {K : Type*} [Field K] [CharZero K]

/-- Squaring removes signs. Multiplication by four flips a two-colouring
on any characteristic zero field, without imposing an ordering on it. -/
theorem doubling_coloring (K : Type*) [Field K] [CharZero K] :
    ∃ p : K → Prop, ∀ x y : K, x ≠ 0 → x = 4*y → (p x ↔ ¬ p y) := by
  let r : Setoid K :=
    { r := fun x y => ∃ i j : ℕ, (4:K)^i * x = 4^j * y
      iseqv := by
        refine ⟨fun x => ⟨0,0,rfl⟩, ?_, ?_⟩
        · rintro x y ⟨i,j,h⟩
          exact ⟨j,i,h.symm⟩
        · rintro x y z ⟨i,j,h⟩ ⟨a,b,k⟩
          refine ⟨a+i,j+b,?_⟩
          rw [pow_add, pow_add, mul_assoc, h, mul_assoc, ← k]
          ring }
  let rep (x : K) := (Quotient.mk r x).out
  have repr (x : K) : ∃ i j : ℕ, (4:K)^i * rep x = 4^j * x := Quotient.mk_out (s := r) x
  choose i j h using repr
  refine ⟨fun x => (i x + j x) % 2 = 0, fun x y hx he => ?_⟩
  have eq : Quotient.mk r x = Quotient.mk r y :=
    Quotient.sound (show r x y from ⟨0,1,by simpa using he⟩)
  have e : rep x = rep y := congrArg Quotient.out eq
  have h0 : y ≠ 0 := fun hy => hx (by rw [he,hy,mul_zero])
  have eqpow : (4:K)^(i y + j x + 1) * y = 4^(i x + j y) * y := by
    calc
      _ = 4^(i y) * (4^(j x) * x) := by rw [he,pow_add,pow_add];ring
      _ = 4^(i x) * (4^(j y) * y) := by rw [← h x,e,← h y];ring
      _ = _ := by rw [pow_add,mul_assoc]
  have ep : (4:ℕ)^(i y + j x + 1) = 4^(i x + j y) := by
    exact_mod_cast mul_right_cancel₀ h0 eqpow
  have := Nat.pow_right_injective (by decide : 2 ≤ 4) ep
  dsimp
  omega

/-- The ratio-two input from the three-orbit comparison in five dimensions. -/
def Ratios (F : Finset (Finset α)) (u : Finset α → K) : Prop :=
  (∀ e ∈ layer F 2, u e ≠ 0) ∧
  ∀ e ∈ layer F 2, ∀ f ∈ layer F 2, Disjoint e f →
    (u e)^2 = 4*(u f)^2 ∨ (u f)^2 = 4*(u e)^2

theorem regular (h : Rules V F) (hm : (layer F 2).card = V.card) :
    ∀ v ∈ V, (through (layer F 2) v).card = 2 := by
  intro v hv
  by_contra hn
  have b := sum_lt_sum (s := V) (fun v _ => deg_two h v) ⟨v,hv,(deg_two h v).lt_of_ne hn⟩
  rw [inc_layer h 2, hm, sum_const, smul_eq_mul] at b
  omega

theorem disjoint_degree (h : Rules V F) (hm : (layer F 2).card = V.card)
    (e : Finset α) (he : e ∈ layer F 2) :
    ((layer F 2).filter (Disjoint e)).card = V.card - 3 := by
  let E := layer F 2
  obtain ⟨hf,c⟩ := mem_filter.mp he
  obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp c
  have xv : x ∈ V := h.inside _ hf (by simp [eq])
  have yv : y ∈ V := h.inside _ hf (by simp [eq])
  have i : through E x ∩ through E y = {e} := by
    ext f
    rw [mem_inter,mem_singleton]
    constructor
    · rintro ⟨hx,hy⟩
      have sub : e ⊆ f := by
        rw [eq,insert_subset_iff,singleton_subset_iff]
        exact ⟨(mem_filter.mp hx).2,(mem_filter.mp hy).2⟩
      exact eq_of_subset_of_card_le sub (by rw [c,(mem_filter.mp (mem_filter.mp hx).1).2]) |>.symm
    rintro rfl
    exact ⟨mem_filter.mpr ⟨he,by simp [eq]⟩,mem_filter.mpr ⟨he,by simp [eq]⟩⟩
  have d := card_union_add_card_inter (through E x) (through E y)
  rw [i, card_singleton, regular h hm x xv, regular h hm y yv] at d
  have sy : E.filter (Disjoint e) = E \ (through E x ∪ through E y) := by
    ext f
    simp [through,eq,disjoint_insert_left]
    tauto
  have sub : through E x ∪ through E y ⊆ E := union_subset (filter_subset _ E) (filter_subset _ E)
  rw [sy,card_sdiff_of_subset sub,hm]
  omega

/-- A regular graph of disjointness of degree two cannot be bipartite on
five vertices. This avoids choosing an ordering of the five-cycle. -/
theorem five_edge_obstruction (h : Rules V F) (hd : V.card = 5)
    {u : Finset α → K} (hr : Ratios F u) : (layer F 2).card ≤ 4 := by
  classical
  by_contra! hn
  have hm : (layer F 2).card = V.card := by have := edges_le h; omega
  let E := layer F 2
  obtain ⟨col, hc⟩ := doubling_coloring K
  let red (e : Finset α) := col ((u e)^2)
  have flip (e) (he : e ∈ E) (f) (hf : f ∈ E) (hef : Disjoint e f) :
      red e ↔ ¬ red f := by
    rcases hr.2 _ he _ hf hef with q|q
    · exact hc _ _ (pow_ne_zero _ (hr.1 _ he)) q
    have : red f ↔ ¬red e := hc _ _ (pow_ne_zero _ (hr.1 _ hf)) q
    tauto
  have count (p : Finset α → Prop) [DecidablePred p] :
      (∑ e ∈ E, ∑ f ∈ E, if Disjoint e f then (if p e then 1 else 0) else 0) =
      (E.filter p).card * 2 := by
    rw [card_filter,sum_mul]
    refine sum_congr rfl ?_
    intro e he
    rw [← sum_filter, sum_const, smul_eq_mul, disjoint_degree h hm e he, hd, Nat.mul_comm]
  have eq : (E.filter red).card * 2 = (E.filter fun e => ¬ red e).card * 2 := by
    rw [← count,← count,sum_comm]
    refine sum_congr rfl ?_
    intro f hf
    refine sum_congr rfl ?_
    intro e he
    by_cases hd : Disjoint e f
    · simp [hd, hd.symm, flip e he f hf hd]
    simp [hd,show ¬ Disjoint f e from fun h => hd h.symm]
  have b := E.card_filter_add_card_filter_not red
  have : E.card = 5 := hm.trans hd
  omega

end Amplitudes

theorem small_family (h : Rules V F) {d : ℕ} :
    mass (d+1) F ≤ 2^(d+1) ∨ (∀ M ∈ F, 2 ≤ M.card) ∨
    ∃ z, {z} ∈ F ∧ ∀ M ∈ F.erase {z}, 2 ≤ M.card := by
  by_cases empty : ∅ ∈ F
  · left
    have e : F = {∅} := by
      ext M
      rw [mem_singleton]
      exact ⟨fun hm => (h.anti _ empty _ hm (empty_subset _)).symm,fun he => he.symm ▸ empty⟩
    simp [mass,e]
  have pos (M) (hm : M ∈ F) : 1 ≤ M.card := card_pos.mpr
    (nonempty_iff_ne_empty.mpr (fun he => empty (he ▸ hm)))
  by_cases c : 2 ≤ (layer F 1).card
  · left
    have two : F.card ≤ 2 := by simpa [star] using h.pair ∅ (by simpa [star] using c)
    have b := sum_le_sum (s := F) (fun M hm =>
      Nat.pow_le_pow_right (by decide : 0 < 2) (show d+1-M.card ≤ d by have := pos M hm;omega))
    rw [sum_const, smul_eq_mul] at b
    rw [pow_succ']
    exact b.trans (Nat.mul_le_mul_right _ two)
  right
  by_cases no : ∀ M ∈ F, 2 ≤ M.card
  · exact Or.inl no
  right
  push_neg at no
  obtain ⟨M,hm,c'⟩ := no
  obtain ⟨z,rfl⟩ := card_eq_one.mp (show M.card = 1 by have := pos M hm;omega)
  refine ⟨z,hm,?_⟩
  intro N hN
  obtain ⟨ne,hf⟩ := mem_erase.mp hN
  by_contra! lt
  have sub : {N,{z}} ⊆ layer F 1 := by
    rw [insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_filter.mpr ⟨hf,by have := pos N hf;omega⟩,mem_filter.mpr ⟨hm,card_singleton z⟩⟩
  exact c (by simpa [ne] using card_le_card sub)

theorem only_edges (h : Rules V F) (hm : (layer F 2).card = V.card)
    (hs : ∀ M ∈ F, 2 ≤ M.card) : F = layer F 2 := by
  refine Subset.antisymm ?_ (filter_subset _ _)
  intro M hm'
  have lo := hs M hm'
  refine mem_filter.mpr ⟨hm',?_⟩
  by_contra ne
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < M.card by omega)
  have := small_deg h hm' (by omega) hv
  rw [regular h hm v (h.inside _ hm' hv)] at this
  omega

omit [DecidableEq α] in
theorem uniform_mass (d k : ℕ) : mass d (layer F k) = (layer F k).card * 2^(d-k) := by
  unfold mass
  rw [← smul_eq_mul, ← sum_const]
  refine sum_congr rfl ?_
  intro M hM
  rw [(mem_filter.mp hM).2]

theorem coatom_edges (h : Rules V F) {M : Finset α} (hm : M ∈ F)
    (hs : 3 ≤ M.card) (hc : V.card = M.card + 1) : (layer F 2).card ≤ 2 := by
  have le := meet_cut h hm hs
  have bd := sum_le_sum (s := V \ M) (fun v _ => deg_two h v)
  rw [sum_const, smul_eq_mul, card_sdiff_of_subset (h.inside _ hm), hc] at bd
  omega

theorem residual_four (h : Rules V F) (hd : V.card = 4)
    (hs : ∀ M ∈ F, 2 ≤ M.card) (hm : (layer F 2).card ≤ 3) : mass 4 F ≤ 12 := by
  by_cases ht : ∃ M ∈ F, V.card ≤ M.card
  · obtain ⟨M,hM,c⟩ := ht
    rw [← hd,top_mass h hM c]
    decide
  push_neg at ht
  have sum : mass 4 F = (layer F 2).card * 4 + (layer F 3).card * 2 := by
    unfold mass
    rw [← num_summands, ← num_summands, ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro M hM
    have := hs M hM
    have := ht M hM
    have e : M.card = 2 ∨ M.card = 3 := by omega
    rcases e with e|e <;> rw [e] <;> decide
  rw [sum]
  by_cases ht : (layer F 3).card = 0
  · omega
  obtain ⟨Q,hQ⟩ := card_pos.mp (Nat.pos_of_ne_zero ht)
  obtain ⟨hf,c⟩ := mem_filter.mp hQ
  have cb := coatom_edges h hf c.ge (by omega)
  by_cases he : (layer F 2).card = 0
  · have sub : layer F 3 ⊆ V.powersetCard 3 := fun M hM =>
      mem_powersetCard.mpr ⟨h.inside _ (mem_filter.mp hM).1,(mem_filter.mp hM).2⟩
    have h4 : (layer F 3).card ≤ 4 := by
      refine (card_le_card sub).trans ?_
      rw [card_powersetCard, hd]
      decide
    omega
  obtain ⟨M,hM⟩ := card_pos.mp (Nat.pos_of_ne_zero he)
  obtain ⟨hf,card⟩ := mem_filter.mp hM
  have := coatom_cap h hf (d := 3) hd (by omega)
  omega

theorem residual_small (h : Rules V F) (hd : V.card ≤ 3)
    (hs : ∀ M ∈ F, 2 ≤ M.card) :
    mass V.card F ≤ (if V.card = 3 then 6 else 1) := by
  by_cases ht : ∃ M ∈ F, V.card ≤ M.card
  · obtain ⟨M,hM,c⟩ := ht
    rw [top_mass h hM c]
    split <;> decide
  push_neg at ht
  by_cases hn : F.Nonempty
  · obtain ⟨M,hM⟩ := hn
    have d : V.card = 3 := by have := hs M hM; have := ht M hM;omega
    have eq : F = layer F 2 := by
      refine Subset.antisymm ?_ (filter_subset _ _)
      intro N hN
      exact mem_filter.mpr ⟨hN, by have := hs N hN; have := ht N hN;omega⟩
    rw [eq,uniform_mass, if_pos d,d]
    have := edges_le h
    omega
  simp [mass,not_nonempty_iff_eq_empty.mp hn]

theorem small_bound (h : Rules V F) (hd : V.card ≤ 4) :
    mass V.card F ≤ if V.card = 4 then 20 else 2 ^ V.card := by
  cases hc : V.card with
  | zero =>
    by_cases hn : F.Nonempty
    · obtain ⟨M,hM⟩ := hn
      have := top_mass h hM (by omega)
      rw [hc] at this
      simp [this]
    simp [mass,not_nonempty_iff_eq_empty.mp hn]
  | succ d =>
    rcases small_family (d := d) h with h0|hs|⟨z,hz,hs⟩
    · split
      next eq => rw [eq] at h0 ⊢;omega
      exact h0
    · by_cases he : V.card = 4
      · rw [if_pos (hc.symm.trans he),hc.symm,he]
        by_cases hm : (layer F 2).card ≤ 3
        · exact (residual_four h he hs hm).trans (by decide)
        have eq : (layer F 2).card = V.card := by have := edges_le h;omega
        rw [only_edges h eq hs,uniform_mass,eq,he]
        decide
      rw [← hc, if_neg he]
      have := residual_small h (by omega) hs
      have e : V.card = 1 ∨ V.card = 2 ∨ V.card = 3 := by omega
      rcases e with e|e|e <;> simp [e] at * <;> omega
    · have hv := h.inside _ hz (mem_singleton_self _)
      have hvd : (V.erase z).card = d := by rw [card_erase_of_mem hv,hc];omega
      have := residual_small (singleton_cut h hz) (by omega) hs
      rw [hvd] at this
      rw [split_mass h hz hc]
      have e : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
      rcases e with e|e|e|e
      · have : F.erase {z} = ∅ := by
          by_contra hn
          obtain ⟨M,hM⟩ := nonempty_iff_ne_empty.mpr hn
          have := hs M hM
          have := card_le_card ((singleton_cut h hz).inside M hM)
          omega
        simp [this,mass,e]
      all_goals simp [e] at this ⊢; omega

/-- In dimension five four residual edges would all have degree two on
four vertices, the excluded four-cycle from the amplitude argument. -/
def NoSquare (F : Finset (Finset α)) : Prop :=
  ∀ z, {z} ∈ F → (layer (F.erase {z}) 2).card ≠ 4

theorem five_bound (h : Rules V F) (hd : V.card = 5) (h4 : NoSquare F) : mass 5 F ≤ 40 := by
  rcases small_family (d := 4) h with h0|hs|⟨z,hz,hs⟩
  · exact h0.trans (by decide)
  · by_cases hm : (layer F 2).card ≤ 4
    · exact (residual_five h hd hs hm).trans (by decide)
    have eq : (layer F 2).card = V.card := by have := edges_le h;omega
    rw [only_edges h eq hs,uniform_mass,eq,hd]
    decide
  have hv := h.inside _ hz (mem_singleton_self _)
  have hvd : (V.erase z).card = 4 := by rw [card_erase_of_mem hv,hd]
  have h' := singleton_cut h hz
  have := residual_four h' hvd hs (by have := h4 _ hz;have := edges_le h';omega)
  rw [split_mass h hz (d := 4) hd]
  omega

/-- The family of masks of orbits missing v, viewed in one lower dimension. -/
def cut (F : Finset (Finset α)) (v : α) :=
  (through F v).image (fun M => M.erase v)

theorem mem_cut {v : α} {M : Finset α} : M ∈ cut F v ↔ v ∉ M ∧ insert v M ∈ F := by
  constructor
  · rintro h
    obtain ⟨N,hn,rfl⟩ := mem_image.mp h
    obtain ⟨hf,hv⟩ := mem_filter.mp hn
    exact ⟨notMem_erase _ _,by rwa [insert_erase hv]⟩
  rintro ⟨hv,hf⟩
  exact mem_image.mpr ⟨insert v M,mem_filter.mpr ⟨hf,mem_insert_self _ _⟩,erase_insert hv⟩

theorem cut_rules (h : Rules V F) (v : α) : Rules (V.erase v) (cut F v) := by
  refine ⟨?_,?_,?_⟩
  · intro M hM i hi
    obtain ⟨hv,hf⟩ := mem_cut.mp hM
    exact mem_erase.mpr ⟨fun he => hv (he ▸ hi),h.inside _ hf (mem_insert_of_mem hi)⟩
  · intro M hM N hN sub
    obtain ⟨hm,hf⟩ := mem_cut.mp hM
    obtain ⟨hn,hg⟩ := mem_cut.mp hN
    have eq := congrArg (fun X : Finset α => X.erase v)
      (h.anti _ hf _ hg (insert_subset_insert v sub))
    simpa [erase_insert hm,erase_insert hn] using eq
  intro S hs
  have ns : v ∉ S := by
    obtain ⟨M,hM⟩ := card_pos.mp (show 0 < (star (layer (cut F v) (S.card+1)) S).card by omega)
    exact fun hv => (mem_cut.mp (mem_filter.mp (mem_filter.mp hM).1).1).1 ((mem_filter.mp hM).2 hv)
  have base {G : Finset (Finset α)} (sub : G ⊆ cut F v) :
      Set.InjOn (fun M : Finset α => insert v M) ↑G := by
    intro M hm N hn eq
    have h1 := (mem_cut.mp (sub hm)).1
    have h2 := (mem_cut.mp (sub hn)).1
    have he := congrArg (fun X : Finset α => X.erase v) eq
    simpa [erase_insert h1,erase_insert h2] using he
  have le : (star (cut F v) S).card ≤ (star F (insert v S)).card := by
    refine card_le_card_of_injOn (fun M => insert v M) ?_ (base (filter_subset _ _))
    intro M hm
    obtain ⟨hf,sub⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨(mem_cut.mp hf).2,insert_subset_insert v sub⟩
  refine le.trans (h.pair _ (hs.trans ?_))
  refine card_le_card_of_injOn (fun M => insert v M) ?_
    (base (Subset.trans (filter_subset _ _) (filter_subset _ _)))
  intro M hm
  obtain ⟨hf,sub⟩ := mem_filter.mp hm
  obtain ⟨hg,c⟩ := mem_filter.mp hf
  obtain ⟨hn,hf'⟩ := mem_cut.mp hg
  exact mem_filter.mpr ⟨mem_filter.mpr
    ⟨hf',by rw [card_insert_of_notMem hn,card_insert_of_notMem ns,c]⟩,insert_subset_insert v sub⟩

theorem cut_mass (v : α) (d : ℕ) : mass d (cut F v) = mass (d+1) (through F v) := by
  unfold mass cut
  rw [sum_image]
  · refine sum_congr rfl ?_
    intro M hM
    have hv := (mem_filter.mp hM).2
    have := card_pos.mpr (show M.Nonempty from ⟨v,hv⟩)
    rw [card_erase_of_mem hv,show d - (M.card-1) = d+1-M.card by omega]
  intro M hm N hn eq
  have he := congrArg (fun X : Finset α => insert v X) eq
  simpa [insert_erase (mem_filter.mp hm).2,insert_erase (mem_filter.mp hn).2] using he

/-- Sharp dimension-six orbit census. The two geometric inputs beyond
the orbit saturation rules are the excluded square on five-dimensional
cuts and the amplitude ratios when an orbit misses just one coordinate. -/
theorem six_bound {K : Type*} [Field K] [CharZero K]
    (h : Rules V F) (hd : V.card = 6)
    (h4 : ∀ v ∈ V, NoSquare (cut F v))
    (hr : ∀ z, {z} ∈ F → ∃ u : Finset α → K, Ratios (F.erase {z}) u) : mass 6 F ≤ 96 := by
  rcases small_family (d := 5) h with h0|hs|⟨z,hz,hs⟩
  · exact h0.trans (by decide)
  · refine six_no_singleton h hd hs ?_
    intro v hv
    rw [← cut_mass v 5]
    exact five_bound (cut_rules h v) (by rw [card_erase_of_mem hv,hd]) (h4 v hv)
  have hv := h.inside _ hz (mem_singleton_self _)
  have hvd : (V.erase z).card = 5 := by rw [card_erase_of_mem hv,hd]
  have h' := singleton_cut h hz
  obtain ⟨u,hu⟩ := hr _ hz
  have := residual_five h' hvd hs (five_edge_obstruction h' hvd hu)
  rw [split_mass h hz (d := 5) hd]
  omega

def neighbors (F : Finset (Finset α)) (V : Finset α) (x : α) :=
  V.filter (fun y => {x,y} ∈ layer F 2)

theorem neighbors_card (h : Rules V F) (x : α) :
    (neighbors F V x).card = (through (layer F 2) x).card := by
  let f (y : α) : Finset α := {x,y}
  have inj : Function.Injective f := by
    intro y z eq
    have h₁ : y = x ∨ y = z := by
      have hy : y ∈ f z := eq ▸ (show y ∈ f y by simp [f])
      simpa [f] using hy
    have h₂ : z = x ∨ z = y := by
      have hz : z ∈ f y := eq.symm ▸ (show z ∈ f z by simp [f])
      simpa [f] using hz
    rcases h₁ with h₁|h₁
    · exact h₂.elim (fun p => h₁.trans p.symm) Eq.symm
    exact h₁
  have e : (neighbors F V x).image f = through (layer F 2) x := by
    ext M
    constructor
    · intro hm
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hm
      exact mem_filter.mpr ⟨(mem_filter.mp hy).2,by simp [f]⟩
    intro hm
    obtain ⟨he,hx⟩ := mem_filter.mp hm
    obtain ⟨hf,c⟩ := mem_filter.mp he
    obtain ⟨y,hy⟩ := card_eq_one.mp (show (M.erase x).card = 1 by rw [card_erase_of_mem hx,c])
    have eq : f y = M := by unfold f;rw [← hy,insert_erase hx]
    have hv : y ∈ V := h.inside _ hf (by rw [← eq];simp [f])
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hv,show f y ∈ layer F 2 by rw [eq];exact he⟩,eq⟩
  rw [← e,card_image_of_injective _ inj]

/-- The regular four-edge obstruction is literally the bipartite square. -/
theorem square_of_four_edges (h : Rules V F) (hd : V.card = 4)
    (hm : (layer F 2).card = 4) :
    ∃ A B : Finset α, A.card = 2 ∧ B.card = 2 ∧ Disjoint A B ∧ A ∪ B = V ∧
      ∀ a ∈ A, ∀ b ∈ B, ({a,b} : Finset α) ∈ F := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < V.card by omega)
  have deg (a) (ha : a ∈ V) : (neighbors F V a).card = 2 := by
    rw [neighbors_card h a,regular h (hm.trans hd.symm) a ha]
  have noSelf (a : α) : a ∉ neighbors F V a := by
    intro ha
    have := (mem_filter.mp (mem_filter.mp ha).2).2
    simp at this
  let B := neighbors F V x
  let A := V \ B
  have hb : B ⊆ V := filter_subset _ _
  have hc : B.card = 2 := deg _ hx
  have ac : A.card = 2 := by unfold A;rw [card_sdiff_of_subset hb,hd,hc]
  have xa : x ∈ A := mem_sdiff.mpr ⟨hx,noSelf _⟩
  refine ⟨A,B,ac,hc,sdiff_disjoint,sdiff_union_of_subset hb,?_⟩
  intro a ha b hB
  have sub : neighbors F V a ⊆ B := by
    intro i hi
    obtain ⟨hiV,he⟩ := mem_filter.mp hi
    by_cases ax : a = x
    · rw [ax] at hi;exact hi
    by_contra hn
    have ia : i ∈ A := mem_sdiff.mpr ⟨hiV,hn⟩
    have ea : A = {a,x} := by
      apply Eq.symm
      apply eq_of_subset_of_card_le
      · exact insert_subset ha (singleton_subset_iff.mpr xa)
      simp [ac,ax]
    rw [ea] at ia
    rcases mem_insert.mp ia with e|e
    · exact noSelf _ (e ▸ hi)
    have ex := mem_singleton.mp e
    have he' : {x,a} ∈ layer F 2 := by rw [pair_comm,← ex];exact he
    exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,he'⟩)
  have eq := eq_of_subset_of_card_le sub (by rw [hc,deg _ (mem_sdiff.mp ha).1])
  rw [← eq] at hB
  exact (mem_filter.mp (mem_filter.mp hB).2).1

/-- A geometric square exclusion supplies the cardinal version used above. -/
theorem noSquare_of_exclusion (h : Rules V F) (hd : V.card = 5)
    (excluded : ∀ z, {z} ∈ F → ∀ A B : Finset α, A.card = 2 → B.card = 2 →
      Disjoint A B → A ∪ B = V.erase z →
      (∀ a ∈ A, ∀ b ∈ B, ({a,b} : Finset α) ∈ F) → False) : NoSquare F := by
  intro z hz hm
  have hv := h.inside _ hz (mem_singleton_self _)
  obtain ⟨A,B,ca,cb,dis,eq,all⟩ :=
    square_of_four_edges (singleton_cut h hz) (by rw [card_erase_of_mem hv,hd]) hm
  exact excluded z hz A B ca cb dis eq fun a ha b hb => (mem_erase.mp (all a ha b hb)).2

end Zakharov.Six.Signs
