import TetraStereo.Gaussian.RealDegreeOnset

/-!
# Graviterra — the sharp bracket for the two adjacent masses 1/2 and 1/3

Just the samples at two, three and four suffice to control the onset.
The full integer data give simultaneous bounds at every real length.
-/

noncomputable section
namespace Graviterra.RealDegree.Bracket

def low (q : ℝ) := max (q*(5/6)-2) 0

def high (q : ℝ) := max (q*(1/2)-1) 0 + max (q*(1/3)-1) 0

def grid (n : ℕ) : ℝ := low ((n:ℝ)+1)

variable {f : ℝ → ℝ} {q a : ℝ}

theorem low_eq (h : 3 ≤ q) : low q = q*(5/6)-2 :=
  max_eq_left (by linarith only [h])

theorem high_eq (h : 3 ≤ q) : high q = q*(5/6)-2 := by
  rw [high,max_eq_left (by linarith only [h] : 0 ≤ q*(1/2)-1),
    max_eq_left (by linarith only [h] : 0 ≤ q*(1/3)-1)]
  ring

theorem three (p : Profile f) (two : f 2 = 0) (mid : f 3 = 1/2) (four : f 4 = 4/3)
    (le : q ≤ 3) : low q ≤ f q ∧ f q ≤ high q := by
  have h := p.after 3 q le
  rw [show (3:ℝ)+1=4 by norm_num,mid,four] at h
  refine ⟨max_le (by linarith only [h]) (p.nonnegative q),?_⟩
  rw [high]
  apply le_add_of_le_of_nonneg _ (le_max_right _ _)
  rcases le_total q 2 with b|b
  · exact (p.mono b).trans (two.trans_le (le_max_right _ _))
  have t := p.convex.2 (Set.mem_univ (2:ℝ)) (Set.mem_univ (3:ℝ)) (sub_nonneg.mpr le)
    (sub_nonneg.mpr b) (by ring)
  simp only [smul_eq_mul,two,mid,show (3-q)*2+(q-2)*3=q by ring] at t
  exact le_max_of_le_left (by linarith only [t])

theorem rate (p : Profile f) (two : f 2 = 0) (mid : f 3 = 1/2) (four : f 4 = 4/3)
    (cut : ∀ x, f x = 0 ↔ x*a ≤ 1) : a ∈ Set.Icc (5/12:ℝ) (1/2) := by
  refine ⟨?_,by linarith only [(cut 2).mp two]⟩
  by_contra! ha
  have pos : 0 < a := by
    by_contra! b
    have e := (cut 3).mpr (by linarith only [b])
    linarith only [mid,e]
  have lim : 1/a ≤ (3:ℝ) := by
    rw [div_le_iff₀ pos]
    by_contra! b
    have e := (cut 3).mpr b.le
    linarith only [mid,e]
  have t := (three p two mid four lim).1
  rw [(cut _).mpr (by rw [div_mul_cancel₀ _ pos.ne']),low] at t
  have c : 12/5 < (1:ℝ)/a := (lt_div_iff₀ pos).mpr (by linarith only [ha])
  linarith only [(le_max_left _ _).trans t,c]

theorem tail (p : Profile f) (sample : ∀ n : ℕ, f ((n:ℝ)+1) = grid n) (le : 3 ≤ q) :
    f q = q*(5/6)-2 := by
  let n := ⌊q-1⌋₊
  let m : ℝ := (n:ℝ)+1
  have l : m ≤ q := by
    have b : (n:ℝ) ≤ q-1 := Nat.floor_le (by linarith only [le])
    unfold m
    linarith only [b]
  have h : q ≤ m+1 := by
    have b : q-1 < (n:ℝ)+1 := Nat.lt_floor_add_one _
    unfold m
    linarith only [b]
  have b : 3 ≤ m := by
    have a : (2:ℕ) ≤ n := Nat.le_floor (by push_cast; linarith only [le])
    have c : (2:ℝ) ≤ n := by exact_mod_cast a
    unfold m
    linarith only [c]
  have h₀ : f m = m*(5/6)-2 := (sample n).trans (low_eq b)
  have h₁ : f (m+1) = (m+1)*(5/6)-2 := by
    simpa only [Nat.cast_succ,m] using (sample (n+1)).trans (low_eq (by
      rw [Nat.cast_succ]; unfold m at b; linarith only [b]))
  have h₂ : f (m+1+1) = (m+1+1)*(5/6)-2 := by
    simpa only [Nat.cast_succ,m] using (sample (n+1+1)).trans (low_eq (by
      rw [Nat.cast_succ,Nat.cast_succ]; unfold m at b; linarith only [b]))
  have t := p.convex.2 (Set.mem_univ m) (Set.mem_univ (m+1))
    (sub_nonneg.mpr h) (sub_nonneg.mpr l) (by ring)
  simp only [smul_eq_mul,show (m+1-q)*m+(q-m)*(m+1)=q by ring,h₀,h₁] at t
  have r := p.after (m+1) q h
  rw [h₁,h₂] at r
  linarith only [r,t]

theorem forced (p : Profile f) (sample : ∀ n : ℕ, f ((n:ℝ)+1) = grid n)
    (cut : ∀ x, f x = 0 ↔ x*a ≤ 1) :
    a ∈ Set.Icc (5/12:ℝ) (1/2) ∧ ∀ x, low x ≤ f x ∧ f x ≤ high x := by
  have h₂ := sample 1
  have h₃ := sample 2
  have h₄ := sample 3
  norm_num [grid,low] at h₂ h₃ h₄
  refine ⟨rate p h₂ h₃ h₄ cut,fun x => ?_⟩
  rcases le_total x 3 with h|h
  · exact three p h₂ h₃ h₄ h
  rw [low_eq h,high_eq h,tail p sample h]
  exact ⟨le_rfl,le_rfl⟩

theorem widest (x : ℝ) :
    high x - low x ≤ 1/5 ∧ (high x - low x = 1/5 ↔ x = 12/5) := by
  rcases le_total 3 x with h|h
  · rw [high_eq h,low_eq h]
    constructor
    · linarith only
    constructor <;> intro e <;> linarith only [e,h]
  rw [high,max_eq_right (by linarith only [h] : x*(1/3)-1 ≤ 0),add_zero,low]
  rcases le_total x 2 with l|l
  · rw [max_eq_right (by linarith only [l] : x*(1/2)-1 ≤ 0),
      max_eq_right (by linarith only [l] : x*(5/6)-2 ≤ 0)]
    constructor
    · linarith only
    constructor <;> intro e <;> linarith only [e,l]
  rw [max_eq_left (by linarith only [l] : 0 ≤ x*(1/2)-1)]
  rcases le_total x (12/5) with b|b
  · rw [max_eq_right (by linarith only [b] : x*(5/6)-2 ≤ 0)]
    constructor
    · linarith only [b]
    constructor <;> intro e <;> linarith only [e]
  rw [max_eq_left (by linarith only [b] : 0 ≤ x*(5/6)-2)]
  constructor
  · linarith only [b]
  constructor <;> intro e <;> linarith only [e]

#print axioms forced
#print axioms widest
#print axioms low_eq
#print axioms high_eq
#print axioms three
#print axioms rate
#print axioms tail

end Graviterra.RealDegree.Bracket
end
