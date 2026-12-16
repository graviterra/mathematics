import TetraStereo.Combinatorics.LeapBoolFibres

/-! # Sharp period threshold for three or more pairs -/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.Paired

open Finset Nat

variable {b n d : ℕ}

/-- Use the first differing coordinate. The last row can also include the exceptional word. -/
def first (z : Word b) (r : ℕ) (u : Fin b × Fin d) (l : Label b) : Prop :=
  (l.1 < u.1 → l.2 = z l.1) ∧
  (l.1 = u.1 → l.2 ≠ z l.1 ∨ (u.1.val + 1 = b ∧ u.2.val < r))

theorem first_spec (hb : 0 < b) (g : Word b → ℕ) (z : Word b)
    (full : ∀ x, x ≠ z → g x = d) (x : Word b) :
    ∃ j : Fin b, ∀ u : Fin b × Fin d,
      Covers (first z (g z)) u x ↔ u.1 = j ∧ u.2.val < g x := by
  by_cases e : x = z
  · subst x
    let j : Fin b := ⟨b-1,by omega⟩
    refine ⟨j,fun u => ?_⟩
    constructor
    · intro h
      obtain ⟨a,c⟩ := ((h u.1).2 rfl).resolve_left (not_not.mpr rfl)
      exact ⟨Fin.ext (by dsimp [j]; omega),c⟩
    rintro ⟨eq,le⟩ i
    exact ⟨fun _ => rfl,fun _ => Or.inr ⟨by rw [eq]; dsimp [j]; omega,le⟩⟩
  let s := univ.filter fun i => x i ≠ z i
  have hs : s.Nonempty := by
    by_contra no
    exact e (funext fun i => by
      by_contra ne
      exact no ⟨i,mem_filter.mpr ⟨mem_univ _,ne⟩⟩)
  let j := s.min' hs
  have ne : x j ≠ z j := (mem_filter.mp (s.min'_mem hs)).2
  have earlier (i) (l : i < j) : x i = z i := by
    by_contra no
    exact (not_le.mpr l) (s.min'_le i (mem_filter.mpr ⟨mem_univ _,no⟩))
  refine ⟨j,fun u => ?_⟩
  constructor
  · intro h
    refine ⟨?_,by rw [full x e];exact u.2.isLt⟩
    rcases lt_trichotomy u.1 j with l|eq|l
    · have a := (((h u.1).2 rfl).resolve_left (not_not.mpr (earlier _ l))).1
      omega
    · exact eq
    exact (ne ((h j).1 l)).elim
  rintro ⟨eq,_⟩ i
  exact ⟨fun h => earlier _ (h.trans_eq eq), fun h => Or.inl (by change i = u.1 at h;rw [h,eq];exact ne)⟩

theorem first_count (hb : 0 < b) (g : Word b → ℕ) (hg : ∀ x, g x ≤ d)
    (z : Word b) (full : ∀ x, x ≠ z → g x = d) (x : Word b) :
    (rows (first z (g z) : Fin b × Fin d → _) univ x).card = g x := by
  classical
  obtain ⟨j,hj⟩ := first_spec hb g z full x
  apply card_eq_of_bijective (fun a h => (j,⟨a,h.trans_le (hg x)⟩))
  · rintro ⟨v,t⟩ m
    obtain ⟨e,w⟩ := (hj _).mp (mem_filter.mp m).2
    exact ⟨_,w,Prod.ext e.symm rfl⟩
  · intro a h
    exact mem_filter.mpr ⟨mem_univ _,(hj _).mpr ⟨rfl,h⟩⟩
  intro a c ha hc eq
  exact congrArg (fun u : Fin b × Fin d => u.2.val) eq

theorem linear (hb : 3 ≤ b) : b < 2^(b-1) := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ b hb ih =>
    rw [show b+1-1 = b-1+1 by omega,pow_succ]
    omega

theorem upper (hb : 3 ≤ b) (hd : 0 < d) (hn : 3 ≤ n)
    (bound : 2^(b-1)*d ≤ n.primeFactors.card) : Exact b d n := by
  have bp : 0 < b := by omega
  have np : 0 < n := by omega
  have room : b*d < n.primeFactors.card :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (linear hb) hd) bound
  have big : b < n.primeFactors.card := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hd) room
  refine ⟨hn,fun g hg => ?_⟩
  by_cases iso : Isolated g d
  · by_cases two : ∃ x y, g x < d ∧ g y < d ∧ x ≠ y
    · obtain ⟨x,y,ax,ay,diff⟩ := two
      obtain ⟨i,ne⟩ : ∃ i, x i ≠ y i := by
        by_contra! e
        exact diff (funext e)
      have defect (a : Bool) : ∃ z, z i = a ∧ g z < d := by
        by_cases e : x i = a
        · exact ⟨x,e,ax⟩
        exact ⟨y,(Bool.eq_not_of_ne (Ne.symm ne)).trans (Bool.eq_not_of_ne (Ne.symm e)).symm,ay⟩
      exact separated bp np g (line i g) (line_count i g hg) (by rw [fibre_size];exact bound)
        (line_separates hb hd g iso i defect)
    have exists_full : ∃ z, ∀ x, x ≠ z → g x = d := by
      by_cases low : ∃ z, g z < d
      · obtain ⟨z,hz⟩ := low
        exact ⟨z,fun x e => (hg x).eq_or_lt.resolve_right (fun lt => two ⟨x,z,lt,hz,e⟩)⟩
      exact ⟨fun _ => false,fun x _ => (hg x).eq_or_lt.resolve_right (fun lt => low ⟨x,lt⟩)⟩
    obtain ⟨z,full⟩ := exists_full
    exact slack bp np g (first z (g z)) univ (first_count bp g hg z full)
      (by simpa using room) big
  exact line_slack bp hd np bound big g hg iso

theorem large_iff (hb : 3 ≤ b) (hd : 0 < d) :
    Exact b d n ↔ 2^(b-1)*d ≤ n.primeFactors.card := by
  have pos := Nat.mul_pos (Nat.two_pow_pos (b-1)) hd
  have two : 2 ≤ 2^(b-1)*d :=
    (show 2 ≤ 2^(b-1) from by have := linear hb; omega).trans (Nat.le_mul_of_pos_right _ hd)
  exact ⟨fun h => lower (by omega) (exact_robust h),fun h => upper hb hd
    ((product_large two).trans ((least_product pos).2 h)) h⟩

theorem robust_large_iff (hb : 3 ≤ b) (hd : 0 < d) :
    Robust b d n ↔ 2^(b-1)*d ≤ n.primeFactors.card :=
  ⟨lower (by omega),fun h => exact_robust ((large_iff hb hd).mpr h)⟩

theorem least_large (hb : 3 ≤ b) (hd : 0 < d) :
    IsLeast {n | Exact b d n} (firstProduct (2^(b-1)*d)) := by
  simp only [large_iff hb hd]
  exact least_product (Nat.mul_pos (Nat.two_pow_pos (b-1)) hd)

assert_kernel_only first_count
assert_kernel_only upper
assert_kernel_only large_iff
assert_kernel_only robust_large_iff
assert_kernel_only least_large

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.Paired
