import TetraStereo.Combinatorics.TernaryCube

/-! # Four independent triangular lifts on every facet of an odd cube -/
namespace Zakharov.TriangleCube
open Finset EmptySimplexPacking FacetPairs
open scoped Classical
variable {d n : ℕ}

abbrev Site (d : ℕ) := (Fin d → Bool) ⊕ (Fin d × Bool)
abbrev Mark (d : ℕ) := Site d × Fin 3
abbrev Palette (d : ℕ) := Fin d → Bool → Option (Fin 3)

def axis (i : Fin d) : Site d → ℤ
  | .inl f => sign (f i)
  | .inr (j,b) => if i = j then sign b else 0

def bit (i j : Fin 3) : ℤ := if i = j then 1 else 0

def val (t : Option (Fin 3)) (k j : Fin 3) : ℤ :=
  match t with
  | none => 2 - 4 * bit k j
  | some i => 2 * bit k j + 3 * bit k i - 1

def row (c : Palette d) (k : Fin 3) : Mark d → ℤ
  | (.inl _, j) => 2 * bit k j
  | (.inr (i,b), j) => val (c i b) k j

def cube (c : Palette d) : Configuration (Mark d) (d+2) :=
  fun l => Fin.cons (row c 1 l) (Fin.cons (row c 2 l) (fun i => axis i l.1))

theorem size (d : ℕ) : Fintype.card (Mark d) = (2^d + 2*d)*3 := by
  simp [Mark,Site,Nat.mul_comm]

theorem total (c : Palette d) (l : Mark d) :
    row c 0 l + row c 1 l + row c 2 l = 2 := by
  have one : ∀ j : Fin 3, 2 * bit 0 j + 2 * bit 1 j + 2 * bit 2 j = 2 := by decide +kernel
  have all : ∀ i : Option (Fin 3), ∀ j : Fin 3,
      val i 0 j + val i 1 j + val i 2 j = 2 := by decide +kernel
  rcases l with ⟨f|⟨i,b⟩,j⟩
  · exact one j
  · exact all (c i b) j

private theorem lower {u : Fin n → ℤ} (dvd : (n : ℤ) ∣ ∑ l, u l)
    (lo : ∀ i, -1 ≤ u i) (strict : ∃ i, -1 < u i) :
    (∑ l, u l) = 0 ∨ (n : ℤ) ≤ ∑ l, u l := by
  obtain ⟨i,hi⟩ := strict
  have lt : (∑ _ : Fin n, (-1:ℤ)) < ∑ l, u l :=
    sum_lt_sum (fun j _ => lo j) ⟨i,mem_univ _,hi⟩
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_neg_one] at lt
  obtain ⟨q,e⟩ := dvd
  rcases lt_trichotomy q 0 with neg|rfl|pos
  · have := mul_le_mul_of_nonneg_left (show q ≤ -1 by omega) (Int.natCast_nonneg n)
    rw [mul_neg_one] at this
    omega
  · left
    rw [e,mul_zero]
  · right
    rw [e]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (show 1 ≤ q by omega) (Int.natCast_nonneg n)

private theorem rigid {u : Fin n → ℤ} (dvd : (n : ℤ) ∣ ∑ l, u l)
    (range : ∀ i, -1 ≤ u i ∧ u i ≤ 1) (nz : (∑ l, u l) ≠ 0) :
    ∃ b, ∀ i, u i = sign b := by
  by_cases strict : ∃ i, -1 < u i
  · have ge := (lower dvd (fun i => (range i).1) strict).resolve_left nz
    refine ⟨true,fun i => ?_⟩
    change u i = 1
    by_contra ne
    have lt : (∑ l, u l) < ∑ _ : Fin n, (1:ℤ) :=
      sum_lt_sum (fun j _ => (range j).2) ⟨i,mem_univ _,by have := range i; omega⟩
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at lt
    omega
  · push_neg at strict
    exact ⟨false,fun i => le_antisymm (strict i) (range i).1⟩

private theorem odd_nonzero {u : Fin n → ℤ} (odd : n % 2 = 1)
    (cong : ∀ i, (u i - 1) % 2 = 0) : (∑ i, u i) ≠ 0 := by
  have dvd : (2 : ℤ) ∣ ∑ i, (u i - 1) :=
    dvd_sum fun i _ => Int.dvd_of_emod_eq_zero (cong i)
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at dvd
  omega

private theorem cancel_two (odd : n % 2 = 1) {z : ℤ} (h : (n : ℤ) ∣ 2*z) :
    (n : ℤ) ∣ z := by
  obtain ⟨k,hk⟩ := h
  have eq : (n : ℤ) = 2 * ((n : ℤ) / 2) + 1 := by omega
  have hd : (n : ℤ) ∣ (n : ℤ)*z - (n : ℤ)*k*((n : ℤ)/2) :=
    dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  rw [←hk, show (n : ℤ)*z - 2*z*((n : ℤ)/2) = z by
    linear_combination z * eq] at hd
  exact hd

private theorem bound (i : Fin d) (s : Site d) : -1 ≤ axis i s ∧ axis i s ≤ 1 := by
  rcases s with f|⟨j,b⟩ <;> simp only [axis,sign] <;> split_ifs <;> omega

private theorem spatial {s : Fin n → Site d} (odd : n % 2 = 1) (dim : d % 2 = 1)
    (dv : ∀ i, (n : ℤ) ∣ ∑ l, axis i (s l)) :
    ∃ i b, ∀ l, axis i (s l) = sign b := by
  by_contra! h
  have zero (i) : ∑ l, axis i (s l) = 0 := by
    by_contra ne
    obtain ⟨b,hb⟩ := rigid (dv i) (fun l => bound i (s l)) ne
    obtain ⟨l,hl⟩ := h i b
    exact hl (hb l)
  have par (l) : ((∑ i, axis i (s l)) - 1) % 2 = 0 := by
    rcases hs : s l with f|⟨j,b⟩
    · exact odd_row dim (.inl f)
    · exact odd_row dim (.inr ((j,b),false))
  apply odd_nonzero odd par
  rw [sum_comm]
  exact sum_eq_zero fun i _ => zero i


private theorem parity_transfer (odd : n % 2 = 1) {t v : Fin n → ℤ}
    (zero : ∑ l, t l = 0) (par : ∀ l, (v l + t l - 1) % 2 = 0) : ∑ l, v l ≠ 0 := by
  have h := odd_nonzero (u := fun l => v l + t l) odd par
  rwa [sum_add_distrib,zero,add_zero] at h

def Pattern (t : Fin n → ℤ) (u : Fin 3 → Fin n → ℤ) (f : Fin n → Fin 3)
    (a : Option (Fin 3)) : Prop :=
  ∀ l, ((t l = -1 ∨ t l = 1) ∧ ∀ k, u k l = 2 * bit k (f l)) ∨
    (t l = 0 ∧ ∀ k, u k l = val a k (f l))

private theorem shift {t : Fin n → ℤ} {u : Fin 3 → Fin n → ℤ} {f : Fin n → Fin 3}
    {a : Fin 3} (odd : n % 2 = 1) (zero : ∑ l, t l = 0)
    (dv : ∀ k, (n : ℤ) ∣ ∑ l, u k l) (pat : Pattern t u f (some a))
    {v w : Fin n} (hv : t v ≠ 0) (hw : t w = 0) : False := by
  have ge (k) (ne : k ≠ a) : (n : ℤ) ≤ ∑ l, u k l := by
    have cases' (l) : ((t l = -1 ∨ t l = 1) ∧ (u k l = 0 ∨ u k l = 2)) ∨
        (t l = 0 ∧ (u k l = -1 ∨ u k l = 1)) := by
      rcases pat l with ⟨h,r⟩|⟨h,r⟩
      · left
        refine ⟨h,?_⟩
        rw [r k]
        unfold bit
        split <;> norm_num
      · right
        refine ⟨h,?_⟩
        rw [r k]
        simp only [val,bit,if_neg ne]
        split <;> norm_num
    exact (lower (dv k) (fun l => by have := cases' l; omega)
      ⟨v,by have := cases' v; omega⟩).resolve_left
        (parity_transfer odd zero (fun l => by have := cases' l; omega))
  have aux : ∀ i : Fin 3, ∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ j ≠ k := by decide +kernel
  obtain ⟨j,k,hj,hk,jk⟩ := aux a
  have pair (l) : u j l + u k l ≤ 2 ∧ (t l = 0 → u j l + u k l < 2) := by
    rcases pat l with ⟨h,r⟩|⟨h,r⟩ <;> rw [r j,r k] <;>
      simp only [val,bit,if_neg hj,if_neg hk] <;> split_ifs <;> omega
  have lt : (∑ l, (u j l + u k l)) < ∑ _ : Fin n, (2:ℤ) :=
    sum_lt_sum (fun l _ => (pair l).1) ⟨w,mem_univ _,(pair w).2 hw⟩
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at lt
  have := ge j hj
  have := ge k hk
  omega

private theorem doubled {t : Fin n → ℤ} {u : Fin 3 → Fin n → ℤ} {f : Fin n → Fin 3}
    (odd : n % 2 = 1) (zero : ∑ l, t l = 0)
    (dv : ∀ k, (n : ℤ) ∣ ∑ l, u k l) (pat : Pattern t u f none)
    (tot : ∀ l, u 0 l + u 1 l + u 2 l = 2)
    {v : Fin n} (hv : t v ≠ 0) : False := by
  let q (k l) := u k l / 2
  have spec (k l) : ((t l = -1 ∨ t l = 1) ∧ q k l = bit k (f l)) ∨
      (t l = 0 ∧ q k l = 1 - 2*bit k (f l)) := by
    dsimp only [q]
    rcases pat l with ⟨h,r⟩|⟨h,r⟩ <;> rw [r k] <;> try simp only [val]
    all_goals omega
  have half (k l) : u k l = 2 * q k l := by
    dsimp only [q]
    rcases pat l with ⟨h,r⟩|⟨h,r⟩ <;> rw [r k] <;> try simp only [val]
    all_goals omega
  have lock (k) (ne : (∑ l, q k l) ≠ 0) : ∀ l, q k l = 1 := by
    have div : (n : ℤ) ∣ ∑ l, q k l := by
      apply cancel_two odd
      rw [mul_sum]
      simp_rw [←half]
      exact dv k
    have small (l) : -1 ≤ q k l ∧ q k l ≤ 1 := by
      have h := spec k l
      unfold bit at h
      split at h <;> omega
    obtain ⟨b,hb⟩ := rigid div small ne
    cases b with
    | true => exact hb
    | false =>
      have h := spec k v
      have bad : q k v = -1 := hb v
      unfold bit at h
      split at h <;> omega
  have nz : ∃ k, (∑ l, q k l) ≠ 0 := by
    by_contra! all
    have one (l) : q 0 l + q 1 l + q 2 l = 1 := by
      have h := tot l
      rw [half,half,half] at h
      omega
    have e := sum_congr (s₁ := univ) rfl (fun l _ => one l)
    simp only [sum_add_distrib,all,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
    omega
  obtain ⟨k,nk⟩ := nz
  obtain ⟨j,ne⟩ := exists_ne k
  have atCorner (l) (hl : t l ≠ 0) : q j l = 0 := by
    have x := spec k l
    have y := spec j l
    have h := lock k nk l
    unfold bit at x y
    split_ifs at x y <;> omega
  have nj : (∑ l, q j l) ≠ 0 := by
    apply parity_transfer odd zero
    intro l
    by_cases hl : t l = 0
    · have := spec j l
      omega
    · have := atCorner l hl
      have := spec j l
      omega
  have := lock j nj v
  have := atCorner v hv
  omega


private theorem labels {f : Fin n → Mark d} {c : Palette d} (odd : n % 2 = 1)
    (fixed : ∀ i j, (f i).1 = (f j).1) (dv : ∀ k, (n : ℤ) ∣ ∑ l, row c k (f l)) :
    ∀ i j, f i = f j := by
  intro i j
  let k := (f i).2
  let u (l) := bit k (f l).2
  have div : (n : ℤ) ∣ ∑ l, u l := by
    have eq (l) : row c k (f l) = row c k ((f i).1,(f l).2) := by rw [←fixed l i]
    have h := dv k
    simp_rw [eq] at h
    dsimp only [u]
    rcases hi : (f i).1 with a|⟨a,b⟩
    · simp only [hi,row,←mul_sum] at h
      exact cancel_two odd h
    · cases he : c a b with
      | none =>
        simp only [hi,row,he,val,sum_sub_distrib,sum_const,card_univ,
          Fintype.card_fin,nsmul_eq_mul,←mul_sum] at h
        have e := (dvd_sub_right (dvd_mul_right (n:ℤ) 2)).mp h
        rw [show (4:ℤ) = 2*2 by rfl,mul_assoc] at e
        exact cancel_two odd (cancel_two odd e)
      | some t =>
        simp only [hi,row,he,val,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,
          Fintype.card_fin,nsmul_eq_mul,←mul_sum] at h
        exact cancel_two odd ((dvd_add_left (dvd_mul_right (n:ℤ) (3 * bit k t))).mp
          ((dvd_sub_left (dvd_mul_right (n:ℤ) 1)).mp h))
  have pos : (∑ l, u l) ≠ 0 := by
    intro h
    have e := (sum_eq_zero_iff_of_nonneg (s := univ) (f := u) (fun l _ => by
      dsimp only [u,bit]; split <;> omega)).mp h i (mem_univ _)
    simp [u,k,bit] at e
  obtain ⟨b,hb⟩ := rigid div (fun l => by dsimp [u,bit]; split <;> omega) pos
  have e := (hb i).trans (hb j).symm
  refine Prod.ext (fixed i j) ?_
  by_contra ne
  simp [u,k,bit,ne] at e

theorem hollow (c : Palette d) (big : 2 ≤ d) (dim : d % 2 = 1)
    (odd : n % 2 = 1) : Hollow n (reduce n (cube c)) := by
  intro f hz
  have dv (k : Fin (d+2)) : (n : ℤ) ∣ ∑ l, cube c (f l) k := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sum]
    simpa only [Pi.zero_apply, Finset.sum_apply, reduce] using congrFun hz k
  have sp (j : Fin d) : (n : ℤ) ∣ ∑ l, axis j (f l).1 := by
    simpa [cube] using dv j.succ.succ
  have tr (k : Fin 3) : (n : ℤ) ∣ ∑ l, row c k (f l) := by
    have x : (n : ℤ) ∣ ∑ l, row c 1 (f l) := by simpa [cube] using dv 0
    have y : (n : ℤ) ∣ ∑ l, row c 2 (f l) := by
      simpa [cube] using dv (Fin.succ (0 : Fin (d+1)))
    have z : (n : ℤ) ∣ ∑ l, row c 0 (f l) := by
      have e := sum_congr (s₁ := univ) rfl (fun l _ => total c (f l))
      simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
      rw [show (∑ l, row c 0 (f l)) = n * (2:ℤ) - (∑ l, row c 1 (f l)) -
        ∑ l, row c 2 (f l) by omega]
      exact dvd_sub (dvd_sub (dvd_mul_right _ _) x) y
    fin_cases k
    · exact z
    · exact x
    · exact y
  obtain ⟨i,b,face⟩ := spatial (s := fun l => (f l).1) odd dim sp
  apply labels odd _ tr
  have const (j) : ∀ v w, axis j (f v).1 = axis j (f w).1 := by
    by_cases ij : i = j
    · subst j
      exact fun v w => (face v).trans (face w).symm
    let t (l) := axis j (f l).1
    by_cases nz : (∑ l, t l) ≠ 0
    · obtain ⟨s,hs⟩ := rigid (sp j) (fun l => bound j (f l).1) nz
      exact fun v w => (hs v).trans (hs w).symm
    have pat : Pattern t (fun k l => row c k (f l)) (fun l => (f l).2) (c i b) := by
      intro l
      have h := face l
      dsimp only [t] at *
      rcases he : f l with ⟨a|⟨a,s⟩,r⟩
      · left
        refine ⟨?_,fun _ => rfl⟩
        cases ha : a j <;> simp [axis,sign,ha]
      · rw [he] at h
        have eq : i = a := by
          by_contra ne
          cases b <;> simp [axis,sign,ne] at h
        subst a
        have es : s = b := by cases s <;> cases b <;> simp [axis,sign] at h ⊢
        subst s
        exact Or.inr ⟨by simp [axis,Ne.symm ij],fun _ => rfl⟩
    by_cases all : ∀ v, t v = 0
    · exact fun v w => (all v).trans (all w).symm
    push_neg at all
    obtain ⟨v,hv⟩ := all
    have ex : ∃ w, t w = 0 := by
      by_contra! hn
      apply odd_nonzero (u := t) odd _ (not_not.mp nz)
      intro l
      have := pat l
      have := hn l
      omega
    obtain ⟨w,hw⟩ := ex
    exfalso
    cases e : c i b with
    | none =>
      rw [e] at pat
      exact doubled odd (not_not.mp nz) tr pat (fun l => total c (f l)) hv
    | some a =>
      rw [e] at pat
      exact shift odd (not_not.mp nz) tr pat hv hw
  intro v w
  have e (j) := const j v w
  haveI : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr big
  generalize (f v).1 = x at *
  generalize (f w).1 = y at *
  rcases x with g|⟨j,s⟩ <;> rcases y with h|⟨k,t⟩
  · congr 1
    funext a
    have ha := e a
    cases hg : g a <;> cases hh : h a <;> simp [axis,sign,hg,hh] at ha ⊢
  · obtain ⟨a,ne⟩ := exists_ne k
    have ha := e a
    cases hg : g a <;> simp [axis,sign,hg,ne] at ha
  · obtain ⟨a,ne⟩ := exists_ne j
    have ha := e a
    cases hh : h a <;> simp [axis,sign,hh,ne] at ha
  · have eq : j = k := by
      by_contra ne
      have ha := e j
      cases s <;> simp [axis,sign,ne] at ha
    subst k
    have ha := e j
    cases s <;> cases t <;> simp [axis,sign] at ha ⊢

theorem unit (c : Palette d) (big : 2 ≤ d) (dim : d % 2 = 1) :
    UnitConfig (cube c) := by
  intro w hw
  obtain ⟨M,stop⟩ := Lattice.Ternary.comparison_eventually (X := cube c) w hw
  exact stop (2*M+1) (by omega) (hollow c big dim (by omega))

theorem all42 (c : Palette 3) : UnitConfig (cube c) ∧ Fintype.card (Mark 3) = 42 :=
  ⟨unit c (by decide) (by decide), by rw [size]; decide⟩

assert_kernel_only size
assert_kernel_only total
assert_kernel_only hollow
assert_kernel_only unit
assert_kernel_only all42
#print axioms Zakharov.TriangleCube.hollow
#print axioms Zakharov.TriangleCube.all42

end Zakharov.TriangleCube
