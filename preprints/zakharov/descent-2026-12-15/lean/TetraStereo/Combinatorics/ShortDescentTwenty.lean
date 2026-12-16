import TetraStereo.Combinatorics.ShortDescentObstruction

/-!
# The 20-label arithmetic for a spatial image with one free coordinate

The hypotheses record incidence counts on the integer simplex of
side three. The moment hypothesis on a zero plane omits the vertex
term since that term is divisible by three. The saturation hypothesis
is the profile of a nine-label middle triangle. Deriving these inputs
from geometry is a separate step.
-/
namespace Zakharov.Transport.Twenty
open Finset

abbrev I := Fin 4

structure Profile where
  mass : ℕ
  d : I → ℕ
  c : I → ℕ
  e : I → I → ℕ
  z : I → ℕ
  y : I → ℕ
  diag : ∀ i, e i i = 0
  point : ∀ i, c i ≤ 2
  edge : ∀ i j, e i j ≤ 2
  zero : ∀ i, z i ≤ 9
  one : ∀ i, y i ≤ 9
  zeros : (∑ i, z i) + (∑ i, c i) = 2 * mass + (∑ i, d i)
  ones : (∑ i, y i) + (∑ i, d i) = mass + 2 * (∑ i, c i)
  levels : ∀ i, z i + y i + d i + (∑ k, e i k) = mass
  middle : ∀ i, y i = 9 → ∀ j, j ≠ i → c j = 2 ∧ e j i = 1
  moment : ∀ i, z i = 9 → ∀ j, j ≠ i →
    (c i + (∑ k ∈ univ.erase i, e k j) + 2 * (∑ k ∈ univ.erase i, e j k)) % 3 = 0

variable (A : Profile)

private theorem cap (v : I → ℕ) (a : ℕ) (h : ∀ i, v i ≤ a) :
    ∑ i, v i ≤ 4*a := by
  simpa [I] using sum_le_sum (s:=univ) (fun i _ => h i)

private theorem off (v : I → ℕ) (a : ℕ) (i : I) (h : ∀ j, j ≠ i → v j ≤ a) :
    ∑ j, v j ≤ 3*a + v i := by
  rw [← sum_erase_add _ _ (mem_univ i)]
  apply Nat.add_le_add_right
  simpa [I,card_erase_of_mem] using
    sum_le_sum (s:=univ.erase i) (fun j hj => h j (mem_erase.mp hj).1)

private theorem all_sat (v : I → ℕ) (a : ℕ) (h : ∀ i, v i ≤ a)
    (he : ∑ i, v i = 4*a) (i : I) : v i = a := by
  have := off v a i (fun j _ => h j)
  have := h i
  omega

private theorem two (i j : I) (ne : j ≠ i) (v : I → ℕ) (hz : v j = 0)
    (he : ∀ k, k ≠ i → k ≠ j → v k = 1) :
    ∑ k ∈ univ.erase i, v k = 2 := by
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨ne,mem_univ _⟩
  rw [← sum_erase_add _ _ hj,hz,add_zero]
  have eq : ∑ k ∈ (univ.erase i).erase j, v k =
      ∑ _k ∈ (univ.erase i).erase j, 1 := by
    exact sum_congr rfl fun k hk =>
      he k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1
  rw [eq]
  simp [I,card_erase_of_mem,hj]

private theorem full (hc : ∑ i, A.c i = 8) (i : I) (hz : A.z i = 9)
    (hy : ∀ j, j ≠ i → A.y j = 9) : False := by
  obtain ⟨j,ne⟩ := exists_ne i
  have c := all_sat A.c 2 A.point hc i
  have x := two i j ne (fun k => A.e k j) (A.diag j)
    (fun k _ h => (A.middle j (hy j ne) k h).2)
  have y := two i j ne (A.e j) (A.diag j)
    (fun k nk h => (A.middle k (hy k nk) j h.symm).2)
  have eq := A.moment i hz j ne
  rw [x,y,c] at eq
  contradiction

private theorem missed (hm : A.mass = 21) (hd : ∑ j, A.d j = 0)
    (hz : ∀ j, A.z j = 9) (i : I) (hy : A.y i = 9) : False := by
  have di : A.d i = 0 := by
    have h := single_le_sum (f:=A.d) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  have row : ∑ k, A.e i k = 3 := by
    have eq := A.levels i
    rw [hz,hy,di,hm] at eq
    omega
  have big (j : I) (ne : j ≠ i) : A.e i j = 2 := by
    have col := two j i ne.symm (fun k => A.e k i) (A.diag i)
      (fun k _ h => (A.middle i hy k h).2)
    have eq := A.moment j (hz j) i ne.symm
    rw [col,(A.middle i hy j ne).1] at eq
    have r := row
    rw [← sum_erase_add _ _ (mem_univ j)] at r
    have := A.edge i j
    omega
  rw [← sum_erase_add _ _ (mem_univ i),A.diag,add_zero] at row
  have eq : ∑ k ∈ univ.erase i, A.e i k = ∑ _k ∈ univ.erase i, 2 := by
    exact sum_congr rfl fun k hk => big k (mem_erase.mp hk).1
  rw [eq] at row
  simp [I,card_erase_of_mem] at row

theorem bound : A.mass ≤ 20 := by
  have z := cap A.z 9 A.zero
  have y := cap A.y 9 A.one
  have c := cap A.c 2 A.point
  have sz := A.zeros
  have sy := A.ones
  by_contra! bad
  have m : A.mass = 21 := by omega
  by_cases h : ∑ i, A.c i = 8
  · by_cases d : ∑ i, A.d i = 1
    · have one := all_sat A.y 9 A.one (by omega)
      have sat : ∃ i, A.z i = 9 := by
        by_contra! no
        have := cap A.z 8 (fun i => by have := A.zero i; have := no i; omega)
        omega
      obtain ⟨i,hi⟩ := sat
      exact full A h i hi (fun j _ => one j)
    · have zero := all_sat A.z 9 A.zero (by omega)
      obtain ⟨i,ne⟩ : ∃ i, A.y i ≠ 9 := by
        by_contra! all
        have : ∑ j, A.y j = 36 := by simp [all,I]
        omega
      apply full A h i (zero i)
      intro j diff
      by_contra no
      have e' : ∑ k, A.y k ≤ 18 + A.y i + A.y j := by
        have hj : j ∈ univ.erase i := mem_erase.mpr ⟨diff,mem_univ _⟩
        rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ _ hj]
        have r : ∑ k ∈ (univ.erase i).erase j, A.y k ≤ 18 := by
          simpa [I,card_erase_of_mem,hj] using
            sum_le_sum (s:=(univ.erase i).erase j) (fun k _ => A.one k)
        omega
      have := A.one i
      have := A.one j
      omega
  · obtain ⟨i,ne⟩ : ∃ i, A.c i ≠ 2 := by
      by_contra! all
      exact h (by simp [all,I])
    have small := off A.y 8 i (fun j diff => by
      have := A.one j
      have n : A.y j ≠ 9 := fun e => ne (A.middle j e i diff.symm).1
      omega)
    have := A.one i
    exact missed A m (by omega) (all_sat A.z 9 A.zero (by omega)) i (by omega)

assert_kernel_only bound
#print axioms Zakharov.Transport.Twenty.bound
end Zakharov.Transport.Twenty
