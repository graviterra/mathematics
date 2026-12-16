import TetraStereo.Combinatorics.LeapBoolCompile

/-! # Cubes indexed by the values off one distinguished coordinate -/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.Paired

open Finset Nat

variable {b n d : ℕ}

abbrev Tail (i : Fin b) := {j : Fin b // j ≠ i} → Bool
abbrev Fibre (i : Fin b) (d : ℕ) := Tail i × Fin d

def cut (i : Fin b) (x : Word b) : Tail i := fun j => x j.val

def glue (i : Fin b) (u : Tail i) (a : Bool) : Word b :=
  fun j => if h : j = i then a else u ⟨j,h⟩

def line (i : Fin b) (g : Word b → ℕ) (u : Fibre i d) (l : Label b) : Prop :=
  if h : l.1 = i then u.2.val < g (glue i u.1 l.2) else u.1 ⟨l.1,h⟩ = l.2

theorem glue_cut (i : Fin b) (x : Word b) : glue i (cut i x) (x i) = x := by
  funext j
  by_cases a : j = i <;> simp [glue,cut,a]

theorem fibre_size (i : Fin b) : Fintype.card (Fibre i d) = 2^(b-1)*d := by
  have c : Fintype.card {j : Fin b // j ≠ i} = b - 1 := by
    simp
  simp [Fibre,Tail,c]

theorem line_iff (i : Fin b) (g : Word b → ℕ) (u : Fibre i d) (x : Word b) :
    Covers (line i g) u x ↔ u.1 = cut i x ∧ u.2.val < g x := by
  have test : line i g u (i,x i) ↔ u.2.val < g (glue i u.1 (x i)) := by simp [line]
  constructor
  · intro h
    have e : u.1 = cut i x := by
      funext j
      simpa [line,j.property,cut] using h j.val
    have a := test.mp (h i)
    rw [e,glue_cut] at a
    exact ⟨e,a⟩
  rintro ⟨e,t⟩ j
  by_cases eq : j = i
  · subst j
    exact test.mpr (by rw [e,glue_cut]; exact t)
  simp [line,eq,e,cut]

theorem line_count (i : Fin b) (g : Word b → ℕ) (hd : ∀ x, g x ≤ d) (x : Word b) :
    (rows (line i g : Fibre i d → _) univ x).card = g x := by
  classical
  apply card_eq_of_bijective (fun a h => (cut i x,⟨a,h.trans_le (hd x)⟩))
  · rintro ⟨v,j⟩ m
    obtain ⟨e,t⟩ := (line_iff _ _ _ _).mp (mem_filter.mp m).2
    exact ⟨_,t,Prod.ext e.symm rfl⟩
  · intro a h
    exact mem_filter.mpr ⟨mem_univ _,(line_iff _ _ _ _).mpr ⟨rfl,h⟩⟩
  intro a c ha hc eq
  exact congrArg (fun u : Fibre i d => u.2.val) eq

def Isolated (g : Word b → ℕ) (d : ℕ) : Prop :=
  ∀ i : Fin b, ∀ x y, g x < d → g y < d → cut i x = cut i y → x = y

theorem line_slack (hb : 0 < b) (hd : 0 < d) (hn : 0 < n)
    (bound : 2^(b-1)*d ≤ n.primeFactors.card) (big : b < n.primeFactors.card)
    (g : Word b → ℕ) (hg : ∀ x, g x ≤ d) (adj : ¬ Isolated g d) : Programs n g := by
  classical
  unfold Isolated at adj
  push Not at adj
  obtain ⟨i,x,y,ax,ay,eq,ne⟩ := adj
  have diff : x i ≠ y i := by
    intro e
    exact ne ((glue_cut i x).symm.trans (by rw [eq,e,glue_cut]))
  let u : Fibre i d := (cut i x,⟨d-1,by omega⟩)
  refine slack hb hn g (line i g) (univ.erase u) ?_ ?_ big
  · intro z
    have no : ¬ Covers (line i g) u z := by
      rw [line_iff]
      rintro ⟨a,w⟩
      change cut i x = cut i z at a
      change d-1 < g z at w
      by_cases e : z i = x i
      · have ez := (glue_cut i z).symm.trans (show glue i (cut i z) (z i) = x by
          rw [← a,e,glue_cut])
        rw [ez] at w
        omega
      have c : z i = y i := by
        have h := Bool.eq_not_of_ne e
        have j := Bool.eq_not_of_ne diff.symm
        exact h.trans j.symm
      have ez := (glue_cut i z).symm.trans (show glue i (cut i z) (z i) = y by
        rw [← a,eq,c,glue_cut])
      rw [ez] at w
      omega
    have eqs : rows (line i g) (univ.erase u) z =
        rows (line i g : Fibre i d → _) univ z := by
      ext v
      by_cases hv : v = u <;> simp [rows,hv,no]
    rw [eqs,line_count i g hg]
  rw [card_erase_of_mem (mem_univ _),Finset.card_univ,fibre_size]
  have := Nat.mul_pos (Nat.two_pow_pos (b-1)) hd
  omega

private theorem third (hb : 3 ≤ b) (i j : Fin b) : ∃ k, k ≠ i ∧ k ≠ j := by
  have lt : ({i,j} : Finset (Fin b)).card < (univ : Finset (Fin b)).card := by
    have := card_insert_le i ({j} : Finset (Fin b))
    rw [card_singleton] at this
    rw [Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨k,_,a⟩ := exists_of_ssubset (ssubset_iff_of_subset (subset_univ _)
    |>.mpr (by
      by_contra! h
      exact (not_le.mpr lt) (card_le_card h)))
  exact ⟨k,by simpa using a⟩

theorem line_separates (hb : 3 ≤ b) (hd : 0 < d) (g : Word b → ℕ)
    (iso : Isolated g d) (i : Fin b) (defect : ∀ a, ∃ x, x i = a ∧ g x < d) :
    Separated (line i g : Fibre i d → _) := by
  let t : Fin d := ⟨d-1,by omega⟩
  have cross (a : Bool) (j : Fin b) (hj : j ≠ i) (c : Bool)
      (eq : ∀ u : Fibre i d, line i g u (i,a) ↔ line i g u (j,c)) : False := by
    obtain ⟨k,ki,kj⟩ := third hb i j
    let z := put (fun _ : Fin b => !c) i a
    let w := put z k c
    have low (x : Word b) (xi : x i = a) (xj : x j = !c) : g x < d := by
      have p := eq (cut i x,t)
      have zz : glue i (cut i x) a = x := by rw [← xi,glue_cut]
      simp [line,hj,zz,cut,xj,t] at p
      omega
    have lz := low z (by simp [z]) (by simp [z,put,hj])
    have lw := low w (by simp [w,z,put,ki.symm]) (by simp [w,z,put,kj.symm,hj])
    have q := iso k z w lz lw (by funext r; simp [w,cut,put,r.property])
    have v := congrFun q k
    simp [z,w,put,ki] at v
  constructor
  · rintro ⟨j,a⟩
    by_cases e : j = i
    · subst j
      obtain ⟨x,hx,c⟩ := defect a
      refine ⟨(cut i x,t),?_⟩
      rw [← hx]
      simp [line,glue_cut,t]
      omega
    exact ⟨(fun _ => !a,t),by simp [line,e]⟩
  rintro ⟨j,a⟩ ⟨k,c⟩ eq
  by_cases hj : j = i
  · subst j
    by_cases hk : k = i
    · subst k
      by_contra ne
      obtain ⟨x,xi,low⟩ := defect a
      have nd : a ≠ c := fun e => ne (by rw [e])
      have hi : g (put x i c) ≥ d := by
        by_contra! lt
        have p := iso i x (put x i c) low lt (by funext r; simp [cut,put,r.property])
        exact nd (xi.symm.trans ((congrFun p i).trans (put_self x i c)))
      have zz : glue i (cut i x) c = put x i c := by
        funext u
        by_cases e : u = i <;> simp [glue,put,cut,e]
      have z : glue i (cut i x) a = x := by rw [← xi,glue_cut]
      have hh := eq (cut i x,t)
      simp [line,z,zz,t] at hh
      omega
    exact (cross a k hk c eq).elim
  by_cases hk : k = i
  · subst k
    exact (cross c j hj a (fun u => (eq u).symm)).elim
  have ac : a = c := by simpa [line,hj,hk] using eq (fun _ => a,t)
  subst c
  by_cases e : j = k
  · rw [e]
  have h := eq ((fun r => if r.val = j then a else !a),t)
  simp [line,hj,hk,Ne.symm e] at h

assert_kernel_only line_count
assert_kernel_only line_slack
assert_kernel_only line_separates

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.Paired
