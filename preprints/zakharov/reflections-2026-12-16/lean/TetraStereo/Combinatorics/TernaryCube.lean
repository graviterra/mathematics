import TetraStereo.Combinatorics.TernaryHoles

/-! # Odd cubes with independent vertical pairs over facet centers -/
namespace Zakharov.FacetPairs
open Finset Edel
open scoped Classical
variable {d : ℕ}
abbrev Label (d : ℕ) := (Fin d → Bool) ⊕ ((Fin d × Bool) × Bool)

def sign (b : Bool) : ℤ := if b then 1 else -1

def loc (i : Fin d) : Label d → ℤ
  | .inl f => sign (f i)
  | .inr ((j,b),_) => if i = j then sign b else 0

def height (h : Fin d → Bool → ℤ) : Label d → ℤ
  | .inl _ => 0
  | .inr ((j,b),t) => h j b * sign t

def model (h : Fin d → Bool → ℤ) : Configuration (Label d) (d+1) :=
  fun l => Fin.cons (height h l) (fun i => loc i l)

theorem odd_row (odd : d % 2 = 1) (l : Label d) : ((∑ i, loc i l) - 1) % 2 = 0 := by
  cases l with
  | inr t =>
    rcases t with ⟨⟨j,b⟩,t⟩
    cases b <;> simp [loc,sign]
  | inl f =>
    have dv : (2 : ℤ) ∣ (∑ i, loc i (.inl f)) - ∑ _ : Fin d, (1 : ℤ) := by
      rw [←sum_sub_distrib]
      apply dvd_sum
      intro i _
      simp only [loc,sign]
      split <;> norm_num
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at dv
    omega

theorem peak {w : Comparison (Label d)} (odd : d % 2 = 1)
    (hw : ∀ i, w.agrees (loc i)) :
    ∃ i b, ∀ j, loc i (w.left j) = sign b := by
  have res := residue (w:=w) (u:=fun l => ∑ i, loc i l) 1 2
    (fun i => odd_row odd (w.left i))
  have ne : ∃ i, avg w (loc i) ≠ 0 := by
    by_contra! all
    have eq : avg w (fun l => ∑ i, loc i l) = ∑ i, avg w (loc i) := by
      simp only [avg,mul_sum]
      exact sum_comm
    rw [eq,sum_eq_zero (fun i _ => all i)] at res
    norm_num at res
  obtain ⟨i,hi⟩ := ne
  have small (l : Label d) : -1 ≤ loc i l ∧ loc i l ≤ 1 := by
    rcases l with f | ⟨⟨j,b⟩,t⟩ <;> simp only [loc,sign] <;> split_ifs <;> omega
  rcases extreme (hw i) (fun j => small (w.left j)) hi with lo|up
  · exact ⟨i,false,lo⟩
  · exact ⟨i,true,up⟩

theorem face_bits (h : Fin d → Bool → ℤ) {i j : Fin d} (ne : i ≠ j) {b : Bool}
    (l : Label d) (e : loc i l = sign b) (m : ℤ) (hm : m = 1 ∨ m = -1) :
    h i b * loc j l + m * height h l = -h i b ∨
    h i b * loc j l + m * height h l = h i b := by
  rcases l with f | ⟨⟨k,c⟩,t⟩
  · cases hh : f j <;> simp [loc,hh,sign,height]
  · have same : i = k := by
      by_contra diff
      cases b <;> simp [loc,diff,sign] at e
    subst k
    have bc : b = c := by
      cases b <;> cases c <;> simp_all [loc,sign]
    subst c
    rcases hm with rfl|rfl <;> cases t <;> simp [loc,ne.symm,height,sign]


theorem distinguish {h : Fin d → Bool → ℤ} (nz : ∀ i b, h i b ≠ 0)
    {l m : Label d} (a : ∀ i, loc i l = loc i m) (z : height h l = height h m) :
    l = m := by
  rcases l with f | ⟨⟨i,b⟩,s⟩ <;> rcases m with g | ⟨⟨j,c⟩,t⟩
  · congr 1
    funext i
    have eq := a i
    cases e : f i <;> cases q : g i <;> simp_all [loc,sign]
  · have := nz j c
    cases t <;> simp [height,sign,this,Ne.symm this] at z
  · have := nz i b
    cases s <;> simp [height,sign,this] at z
  · have eq := a i
    have ij : i = j := by
      by_contra ne
      cases b <;> simp [loc,sign,ne] at eq
    subst j
    have bc : b = c := by cases b <;> cases c <;> simp_all [loc,sign]
    subst c
    have := nz i b
    simp only [height] at z
    have e := mul_left_cancel₀ this z
    cases s <;> cases t <;> simp_all [sign]

theorem unit {h : Fin d → Bool → ℤ} (big : 2 ≤ d) (odd : d % 2 = 1)
    (nz : ∀ i b, h i b ≠ 0) : UnitConfig (model h) := by
  intro w hw
  have z : w.agrees (height h) := by simpa [model] using hw 0
  have a (i) : w.agrees (loc i) := by simpa [model] using hw i.succ
  obtain ⟨i,b,fix⟩ := peak odd a
  have both (j) (ne : i ≠ j) : Fixed w (loc j) ∧ Fixed w (height h) := by
    have pair (m : ℤ) (hm : m = 1 ∨ m = -1) :=
      two (((a j).scale (h i b)).plus (z.scale m)) (-h i b) (h i b)
        (fun l => face_bits h ne (w.left l) (fix l) m hm)
    constructor <;> intro u v <;> have x := pair 1 (Or.inl rfl) u v <;>
      have y := pair (-1) (Or.inr rfl) u v <;> dsimp only at x y
    · apply mul_left_cancel₀ (nz i b)
      omega
    · omega
  obtain ⟨u,v,ne⟩ := w.mixed
  haveI : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr big
  obtain ⟨j,hj⟩ := exists_ne i
  apply ne
  apply distinguish nz _ ((both j hj.symm).2 u v)
  intro k
  by_cases eq : i = k
  · subst k
    exact (fix u).trans (fix v).symm
  exact (both k eq).1 u v

theorem count (d : ℕ) : Fintype.card (Label d) = 2^d + 4*d := by
  simp [Label]
  ring

assert_kernel_only odd_row
assert_kernel_only peak
assert_kernel_only face_bits
assert_kernel_only distinguish
assert_kernel_only unit
assert_kernel_only count
#print axioms Zakharov.FacetPairs.unit

end Zakharov.FacetPairs
