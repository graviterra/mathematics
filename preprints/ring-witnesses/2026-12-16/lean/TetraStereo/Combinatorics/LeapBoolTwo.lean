import TetraStereo.Combinatorics.LeapBoolOne

/-! # Two coordinates with at least two levels -/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.Paired

open Finset Nat

variable {b n d : ℕ}

theorem coord (i : Fin 2) : i = 0 ∨ i = 1 := by omega

def axis (t : Fin d) : Fin 2 := if t.val = 0 then 0 else 1

def square (g : Word 2 → ℕ) (u : Bool × Fin d) (l : Label 2) : Prop :=
  if l.1 = axis u.2 then l.2 = u.1 else
    u.2.val < g (fun j => if j = axis u.2 then u.1 else l.2)

theorem square_iff (g : Word 2 → ℕ) (u : Bool × Fin d) (x : Word 2) :
    Covers (square g) u x ↔ x (axis u.2) = u.1 ∧ u.2.val < g x := by
  have eq (hx : x (axis u.2) = u.1) (i : Fin 2) (hi : i ≠ axis u.2) :
      square g u (i,x i) ↔ u.2.val < g x := by
    have e : (fun j => if j = axis u.2 then u.1 else x i) = x := by
      funext j
      by_cases a : j = axis u.2
      · simp [a,hx]
      have b : j = i := by omega
      simp [b,hi]
    simp [square,hi,e]
  constructor
  · intro h
    have a : x (axis u.2) = u.1 := by simpa [square] using h (axis u.2)
    have ex : ∃ i : Fin 2, i ≠ axis u.2 := by
      rcases coord (axis u.2) with r|r
      · exact ⟨1,by omega⟩
      exact ⟨0,by omega⟩
    obtain ⟨i,hi⟩ := ex
    exact ⟨a,(eq a i hi).mp (h i)⟩
  rintro ⟨hx,gt⟩ i
  by_cases hi : i = axis u.2
  · simp [square,hi,hx]
  exact (eq hx i hi).mpr gt

theorem square_count (g : Word 2 → ℕ) (hg : ∀ x, g x ≤ d) (x : Word 2) :
    (rows (square g : Bool × Fin d → _) univ x).card = g x := by
  classical
  let t (a : ℕ) (h : a < g x) : Fin d := ⟨a,h.trans_le (hg x)⟩
  apply card_eq_of_bijective (fun a h => (x (axis (t a h)), t a h))
  · rintro ⟨v,j⟩ m
    obtain ⟨e,w⟩ := (square_iff _ _ _).mp (mem_filter.mp m).2
    exact ⟨_,w,Prod.ext e rfl⟩
  · intro a h
    exact mem_filter.mpr ⟨mem_univ _,(square_iff _ _ _).mpr ⟨rfl,h⟩⟩
  intro a c ha hc eq
  exact congrArg (fun u : Bool × Fin d => u.2.val) eq

theorem cap_two (hn : 0 < n) {D : Finset ℕ} {p q : ℕ}
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors)
    (a : p ∉ D) (c : q ∉ D) (ne : p ≠ q) : 2 ≤ capacity n D := by
  have l := (Nat.le_mul_of_pos_left (p-1) (blocks_pos hn)).trans (cap_miss hn hp a)
  have r := (Nat.le_mul_of_pos_left (q-1) (blocks_pos hn)).trans (cap_miss hn hq c)
  have := (prime_of_mem_primeFactors hp).two_le
  have := (prime_of_mem_primeFactors hq).two_le
  omega

theorem two_upper (hd : 2 ≤ d) (h : 2*d ≤ n.primeFactors.card) : Exact 2 d n := by
  have hn := (product_large (r := 2) (by decide)).trans
    ((least_product (by decide : 0 < 2)).2 (show 2 ≤ n.primeFactors.card by omega))
  have np : 0 < n := by omega
  refine ⟨hn,fun g hg => ?_⟩
  let U := (univ : Finset (Bool × Fin d))
  obtain ⟨e,he⟩ := Function.Embedding.exists_of_card_le_finset
    (α := ↥U) (s := n.primeFactors) (by simpa [U] using h)
  refine compile (by decide) np g (square g) U (square_count g hg)
    e (fun u => he ⟨u,rfl⟩) ?_
  intro f _ inc l
  let addr (u : Bool × Fin d) := e ⟨u,mem_univ _⟩
  have pa (u) : addr u ∈ n.primeFactors := he ⟨_,rfl⟩
  have mem (u : Bool × Fin d) (m) : addr u ∈ f m ↔ square g u m := by
    rw [inc]
    exact ⟨fun ⟨v,a,h⟩ => by rw [e.injective a] at h;exact h,fun h => ⟨_,rfl,h⟩⟩
  have ax (i : Fin 2) : ∃ t : Fin d, axis t = i := by
    rcases coord i with rfl|rfl
    · exact ⟨⟨0,by omega⟩,rfl⟩
    exact ⟨⟨1,by omega⟩,rfl⟩
  have same (m r : Label 2) (a : f m = f r) (eq : m.1 = r.1) : m = r := by
    obtain ⟨t,ht⟩ := ax m.1
    have v : addr (m.2,t) ∈ f r := by
      rw [← a,mem]
      simp [square,ht]
    rw [mem] at v
    simp [square,ht,eq] at v
    exact Prod.ext eq v.symm
  let S := univ.filter fun m => f m = f l
  have two : S.card ≤ 2 := by
    have a : S.card ≤ (univ : Finset (Fin 2)).card := by
      apply card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _)
      intro m hm r hr
      have w (x) (hx : x ∈ S) : f x = f l := (mem_filter.mp hx).2
      exact same m r ((w m hm).trans (w r hr).symm)
    simpa using a
  obtain ⟨t,ht⟩ := ax l.1
  have no (m : Label 2) (w : Fin d) (hw : axis w = m.1) :
      addr (!m.2,w) ∉ f m := by simp [mem,square,hw]
  by_cases small : S.card ≤ 1
  · exact small.trans (cap_one np (pa _) (no l t ht))
  obtain ⟨m,hm,diff⟩ := exists_mem_ne (not_le.mp small) l
  have fm : f m = f l := (mem_filter.mp hm).2
  have ne : m.1 ≠ l.1 := fun a => diff (same m l fm a)
  obtain ⟨w,hw⟩ := ax m.1
  have miss := no m w hw
  rw [fm] at miss
  apply two.trans (cap_two np (pa _) (pa _) miss (no l t ht) ?_)
  intro eq
  have eq' : w = t := congrArg (fun v : ↥U => v.val.2) (e.injective eq)
  exact ne (hw.symm.trans ((congrArg axis eq').trans ht))

theorem two_iff (hd : 2 ≤ d) : Exact 2 d n ↔ 2*d ≤ n.primeFactors.card := by
  exact ⟨fun h => by simpa using lower (by decide) (exact_robust h),two_upper hd⟩

theorem robust_two_iff (hd : 2 ≤ d) : Robust 2 d n ↔ 2*d ≤ n.primeFactors.card := by
  exact ⟨fun h => by simpa using lower (by decide) h,fun h => exact_robust (two_upper hd h)⟩

theorem least_two_deep (hd : 2 ≤ d) :
    IsLeast {n | Exact 2 d n} (firstProduct (2*d)) := by
  simp only [two_iff hd]
  exact least_product (by omega)

assert_kernel_only square_count
assert_kernel_only cap_two
assert_kernel_only two_upper
assert_kernel_only two_iff
assert_kernel_only robust_two_iff
assert_kernel_only least_two_deep

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.Paired
