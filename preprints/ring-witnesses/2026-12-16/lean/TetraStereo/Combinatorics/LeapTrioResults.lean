import TetraStereo.Combinatorics.LeapTrioSeparation

/-! # Three pooled observations recover the original prime period through 29 flips -/
namespace TetraStereo.Combinatorics.Universal.Recover.Intrinsic.Trio
open Finset Defect
variable {w v : ZMod 210 → Bool} {x y : ℕ → Bool} {p j W : ℕ}

def readThree (w : ZMod 210 → Bool) := (traffic w 1, traffic w 5, traffic w 119)

theorem normalize_readings (h : readThree w = readThree v)
    (a : upCount w ≤ 105) (b : upCount v ≤ 105) : Same w v (upCount w) := by
  simp only [readThree,Prod.mk.injEq] at h
  have u : upCount v = upCount w := by
    rw [← total_eq v b,← total_eq w a,total,total,h.1]
  have c := (parity w).1
  have d := (parity v).1
  rw [u] at d
  obtain ⟨e,f⟩ := contrast w
  obtain ⟨g,i⟩ := contrast v
  exact ⟨rfl,u,a,by omega,by omega⟩

theorem separated (a : PrimeWord 210 p x) (b : PrimeWord 210 j y)
    (u : Close x w 29) (z : Close y v 29) (lt : p < j) :
    readThree w ≠ readThree v := by
  intro eq
  obtain ⟨r,s,c,d,e,f⟩ := normalize a.2.2 u
  obtain ⟨t,m,l,o,k,n⟩ := normalize b.2.2 z
  have eq' : readThree s = readThree m := by unfold readThree; rw [e,k]; exact eq
  have h := normalize_readings eq' (by omega) (by omega)
  have A : PrimeWord 210 p r := ⟨a.1,a.2.1,c⟩
  have B : PrimeWord 210 j t := ⟨b.1,b.2.1,l⟩
  have hp := prime_210 a.1 a.2.1
  have hj := prime_210 b.1 b.2.1
  simp at hp hj
  rcases hp with rfl|rfl|rfl|rfl
  · exact exclude_two h A B d o (by omega)
  · exact exclude_three h A B d o (by omega)
  · have : j = 7 := by omega
    subst j
    exact exclude_five h A B d o
  omega

/-- No shared triple can have two different latent labels. -/
theorem three_exact (a : PrimeWord 210 p x) (b : PrimeWord 210 j y)
    (u : Close x w 29) (z : Close y v 29) (eq : readThree w = readThree v) : p = j := by
  rcases lt_trichotomy p j with l|l|l
  · exact (separated a b u z l eq).elim
  · exact l
  exact (separated b a z u l eq.symm).elim

def compatible (r : ℕ × ℕ × ℕ) (p : ℕ) : Prop :=
  ∃ x w, PrimeWord 210 p x ∧ Close x w 29 ∧ readThree w = r

/-- Specification by unique compatibility. Invalid triples return no label. -/
noncomputable def decode (r : ℕ × ℕ × ℕ) : Option ℕ := by
  classical
  exact if h : ∃ p, compatible r p then some (Classical.choose h) else none

theorem decoder (a : PrimeWord 210 p x) (u : Close x w 29) :
    decode (traffic w 1, traffic w 5, traffic w 119) = some p := by
  have h : ∃ j, compatible (readThree w) j := ⟨p,x,w,a,u,rfl⟩
  have t := Classical.choose_spec h
  obtain ⟨y,v,b,z,e⟩ := t
  change decode (readThree w) = _
  rw [decode,dif_pos h,three_exact b a z u e]

assert_kernel_only normalize_readings
assert_kernel_only separated
assert_kernel_only three_exact
assert_kernel_only decoder
assert_kernel_only impossible_30
end TetraStereo.Combinatorics.Universal.Recover.Intrinsic.Trio
