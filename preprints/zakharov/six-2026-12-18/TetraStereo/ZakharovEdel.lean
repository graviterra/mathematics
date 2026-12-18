import TetraStereo.Zakharov

/-!
# The 42 labels of Edel's construction in the intrinsic lattice model

Y. Edel (2008), Theorem 16, Lemmas 18–19. Translate every coordinate
by -1. A noncentral integral average forces an entire block to be fixed.
-/

namespace Zakharov.Edel
open Finset

variable {ι : Type} {w : Comparison ι} {u v : Row ι}

def avg (w : Comparison ι) (u : Row ι) : ℤ :=
  ∑ j, w.coeff j * u (w.right j)

def Fixed (w : Comparison ι) (u : Row ι) :=
  ∀ i j, u (w.left i) = u (w.left j)

theorem two (h : w.agrees u) (a b : ℤ)
    (hb : ∀ i, u (w.left i) = a ∨ u (w.left i) = b) : Fixed w u := by
  by_cases eq : a = b
  · intro i j
    have := hb i
    have := hb j
    omega
  let f : Row ι := fun x => if u x = a then 0 else 1
  have he (i : Fin w.len) : u (w.left i) + -a = (b-a) * f (w.left i) := by
    unfold f
    have ht := hb i
    split <;> simp only [mul_zero, mul_one] <;> omega
  have hf : w.agrees f := Comparison.agrees.cancel (show b-a ≠ 0 by omega)
    ((h.plus (w.constant (-a))).congr he)
  have hs : ∀ i j, f (w.left i) = f (w.left j) := by
    rcases hf.integral.binary (fun i => by unfold f; split <;> simp) with h₀|h₁
    · exact fun i j => (h₀ i).trans (h₀ j).symm
    · exact fun i j => (h₁ i).trans (h₁ j).symm
  intro i j
  have h₁ := he i
  rw [hs i j] at h₁
  have h₂ := he j
  omega

theorem extreme (h : w.agrees u)
    (hb : ∀ i, -1 ≤ u (w.left i) ∧ u (w.left i) ≤ 1)
    (hn : avg w u ≠ 0) :
    (∀ i, u (w.left i) = -1) ∨ (∀ i, u (w.left i) = 1) := by
  change ∑ i, u (w.left i) = (w.len : ℤ) * avg w u at h
  by_cases neg : avg w u < 0
  · left
    by_contra! no
    obtain ⟨i,hi⟩ := no
    have hl : ∑ _ : Fin w.len, (-1:ℤ) < ∑ j, u (w.left j) :=
      sum_lt_sum (fun j _ => (hb j).1) ⟨i,mem_univ _, by have := hb i; omega⟩
    simp only [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hl
    exact hl.not_ge (mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _))
  · right
    by_contra! no
    obtain ⟨i,hi⟩ := no
    have hl : ∑ j, u (w.left j) < ∑ _ : Fin w.len, (1:ℤ) :=
      sum_lt_sum (fun j _ => (hb j).2) ⟨i,mem_univ _, by have := hb i; omega⟩
    simp only [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hl
    exact hl.not_ge (mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _))

theorem avg_add (w : Comparison ι) (u v : Row ι) :
    avg w (fun i => u i + v i) = avg w u + avg w v := by
  simp [avg,mul_add,Finset.sum_add_distrib]

theorem residue (r m : ℤ) (h : ∀ i, (u (w.left i) - r) % m = 0) :
    m ∣ avg w u - r := by
  have he : avg w u - r = ∑ j, w.coeff j * (u (w.right j) - r) := by
    simp [avg,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,w.mass]
  rw [he]
  apply Finset.dvd_sum
  intro j _
  apply dvd_mul_of_dvd_right
  obtain ⟨i,hi⟩ := w.support j
  rw [← hi]
  exact Int.dvd_of_emod_eq_zero (h i)


abbrev I := Fin 3 × Fin 14

def x (i : I) : ℤ := (i.1.val : ℤ) - 1
def y (i : I) : ℤ :=
  (if i.1 = 1 then 1 else 0) - (if i.2.val < 6 then 0 else 1)

def z (i : I) : ℤ := ([-1,-1,0,1,1,0,-1,0,0,-1,1,0,0,1] : List ℤ).getD i.2.val 0
def u₃ (i : I) : ℤ := ([-1,0,-1,1,0,1,0,-1,0,-1,0,1,0,1] : List ℤ).getD i.2.val 0
def v₃ (i : I) : ℤ := ([0,-1,-1,0,1,1,0,0,-1,-1,0,0,1,1] : List ℤ).getD i.2.val 0

def coords (i : I) (j : Fin 5) : ℤ := [x i, y i, z i, u₃ i, v₃ i].getD j.val 0

private theorem x_range : ∀ k : Fin 3, ∀ l : Fin 14,
    -1 ≤ x (k,l) ∧ x (k,l) ≤ 1 ∧ -1 ≤ y (k,l) ∧ y (k,l) ≤ 1 ∧
    (x (k,l) ≠ 0 → y (k,l) = -1 ∨ y (k,l) = 0) ∧
    (y (k,l) = -1 → x (k,l) = -1 ∨ x (k,l) = 1) ∧
    (y (k,l) = 1 → x (k,l) = 0) ∧
    (l.val < 6 → y (k,l) = 0 ∨ y (k,l) = 1) ∧
    (6 ≤ l.val → y (k,l) = 0 ∨ y (k,l) = -1) ∧
    (x (k,l) + y (k,l) + z (k,l) + u₃ (k,l) + v₃ (k,l) - 1) % 2 = 0 := by
  decide +kernel

private theorem z_range : ∀ l : Fin 14,
    ((z (0,l) = 0 ∨ z (0,l) = 1) ∧ (u₃ (0,l) = 0 ∨ u₃ (0,l) = 1) ∧
       (v₃ (0,l) = 0 ∨ v₃ (0,l) = 1) ∨
     (z (0,l) = 0 ∨ z (0,l) = -1) ∧ (u₃ (0,l) = 0 ∨ u₃ (0,l) = -1) ∧
       (v₃ (0,l) = 0 ∨ v₃ (0,l) = -1)) ∧
    (l.val < 6 → (z (0,l) + u₃ (0,l) + v₃ (0,l) - 2) % 4 = 0) ∧
    (6 ≤ l.val → (z (0,l) + u₃ (0,l) + v₃ (0,l) - 1) % 2 = 0) := by
  decide +kernel

private theorem identify : ∀ k l : Fin 14,
    z (0,k) = z (0,l) → u₃ (0,k) = u₃ (0,l) → v₃ (0,k) = v₃ (0,l) → k = l := by
  decide +kernel

private theorem x_pair : ∀ k l : Fin 3, ∀ j : Fin 14,
    y (k,j) = y (l,j) → (x (k,j) = 0 ↔ x (l,j) = 0) := by
  decide +kernel


variable {q : Comparison I}

private theorem xy (i : I) :
    -1 ≤ x i ∧ x i ≤ 1 ∧ -1 ≤ y i ∧ y i ≤ 1 ∧
    (x i ≠ 0 → y i = -1 ∨ y i = 0) ∧
    (y i = -1 → x i = -1 ∨ x i = 1) ∧
    (y i = 1 → x i = 0) ∧
    (i.2.val < 6 → y i = 0 ∨ y i = 1) ∧
    (6 ≤ i.2.val → y i = 0 ∨ y i = -1) ∧
    (x i + y i + z i + u₃ i + v₃ i - 1) % 2 = 0 :=
  x_range i.1 i.2

private theorem zuv (i : I) :
    ((z i = 0 ∨ z i = 1) ∧ (u₃ i = 0 ∨ u₃ i = 1) ∧ (v₃ i = 0 ∨ v₃ i = 1) ∨
     (z i = 0 ∨ z i = -1) ∧ (u₃ i = 0 ∨ u₃ i = -1) ∧ (v₃ i = 0 ∨ v₃ i = -1)) ∧
    (i.2.val < 6 → (z i + u₃ i + v₃ i - 2) % 4 = 0) ∧
    (6 ≤ i.2.val → (z i + u₃ i + v₃ i - 1) % 2 = 0) :=
  z_range i.2

private theorem not_fixed (hx : q.agrees x) (hy : q.agrees y)
    (hz : Fixed q z) (hu : Fixed q u₃) (hv : Fixed q v₃) : False := by
  obtain ⟨i,j,hij⟩ := q.mixed
  have hb (k l) : (q.left k).2 = (q.left l).2 :=
    identify _ _ (hz k l) (hu k l) (hv k l)
  have fy : Fixed q y := by
    by_cases h : (q.left i).2.val < 6
    · apply two hy 0 1
      intro k
      exact (xy _).2.2.2.2.2.2.2.1 (by rw [hb k i]; exact h)
    · apply two hy 0 (-1)
      intro k
      exact (xy _).2.2.2.2.2.2.2.2.1 (by rw [hb k i]; omega)
  have hk (k) : x (q.left k) = 0 ↔ x (q.left i) = 0 := by
    have h := fy k i
    unfold y at h
    rw [hb k i] at h
    exact x_pair (q.left k).1 (q.left i).1 (q.left i).2 h
  have he : x (q.left i) = x (q.left j) := by
    by_cases h : x (q.left i) = 0
    · exact h.trans ((hk j).mpr h).symm
    · apply two hx (-1) 1 _ i j
      intro k
      have := mt (hk k).mp h
      have := xy (q.left k)
      omega
  apply hij
  refine Prod.ext (Fin.ext ?_) (hb i j)
  unfold x at he
  omega

private theorem block_two (hx : q.agrees x) (hy : q.agrees y)
    (h : avg q x ≠ 0 ∨ avg q y ≠ 0) : Fixed q x ∧ Fixed q y := by
  rcases h with h|h
  · have H := extreme hx (fun i => ⟨(xy _).1,(xy _).2.1⟩) h
    constructor
    · intro i j
      rcases H with H|H <;> exact (H i).trans (H j).symm
    · apply two hy (-1) 0
      intro i
      exact (xy _).2.2.2.2.1 (by rcases H with H|H <;> have := H i <;> omega)
  · have H := extreme hy (fun i => ⟨(xy _).2.2.1,(xy _).2.2.2.1⟩) h
    constructor
    · rcases H with H|H
      · exact two hx (-1) 1 fun i => (xy _).2.2.2.2.2.1 (H i)
      · exact fun i j => ((xy _).2.2.2.2.2.2.1 (H i)).trans
          ((xy _).2.2.2.2.2.2.1 (H j)).symm
    · intro i j
      rcases H with H|H <;> exact (H i).trans (H j).symm

private theorem block_three (hz : q.agrees z) (hu : q.agrees u₃) (hv : q.agrees v₃)
    (h : avg q z ≠ 0 ∨ avg q u₃ ≠ 0 ∨ avg q v₃ ≠ 0) :
    Fixed q z ∧ Fixed q u₃ ∧ Fixed q v₃ := by
  have same : ∃ b : ℤ, ∀ i, (z (q.left i) = 0 ∨ z (q.left i) = b) ∧
      (u₃ (q.left i) = 0 ∨ u₃ (q.left i) = b) ∧
      (v₃ (q.left i) = 0 ∨ v₃ (q.left i) = b) := by
    rcases h with h|h|h
    · rcases extreme hz (fun i => by have := (zuv (q.left i)).1; omega) h with e|e
      · exact ⟨-1,fun i => ((zuv _).1.resolve_left (by have := e i; omega))⟩
      · exact ⟨1,fun i => ((zuv _).1.resolve_right (by have := e i; omega))⟩
    · rcases extreme hu (fun i => by have := (zuv (q.left i)).1; omega) h with e|e
      · exact ⟨-1,fun i => ((zuv _).1.resolve_left (by have := e i; omega))⟩
      · exact ⟨1,fun i => ((zuv _).1.resolve_right (by have := e i; omega))⟩
    · rcases extreme hv (fun i => by have := (zuv (q.left i)).1; omega) h with e|e
      · exact ⟨-1,fun i => ((zuv _).1.resolve_left (by have := e i; omega))⟩
      · exact ⟨1,fun i => ((zuv _).1.resolve_right (by have := e i; omega))⟩
  obtain ⟨b,hb⟩ := same
  exact ⟨two hz 0 b (fun i => (hb i).1),two hu 0 b (fun i => (hb i).2.1),
    two hv 0 b (fun i => (hb i).2.2)⟩


theorem unit : UnitConfig coords := by
  intro q hq
  have hx : q.agrees x := hq 0
  have hy : q.agrees y := hq 1
  have hz : q.agrees z := hq 2
  have hu : q.agrees u₃ := hq 3
  have hv : q.agrees v₃ := hq 4
  have middle : ¬ (avg q z ≠ 0 ∨ avg q u₃ ≠ 0 ∨ avg q v₃ ≠ 0) := by
    intro h
    obtain ⟨fz,fu,fv⟩ := block_three hz hu hv h
    exact not_fixed hx hy fz fu fv
  push_neg at middle
  have parity : 2 ∣ avg q (fun i => x i + y i + z i + u₃ i + v₃ i) - 1 :=
    residue _ _ (fun i => (xy _).2.2.2.2.2.2.2.2.2)
  simp only [avg_add] at parity
  obtain ⟨fx,fy⟩ := block_two hx hy (by omega)
  obtain ⟨i,_,_⟩ := q.mixed
  have block (k) : (q.left k).2.val < 6 ↔ (q.left i).2.val < 6 := by
    have h₁ := fx k i
    have h₂ := fy k i
    unfold x at h₁
    have eq : (q.left k).1 = (q.left i).1 := Fin.ext (by omega)
    unfold y at h₂
    rw [eq] at h₂
    split_ifs at h₂ <;> omega
  by_cases hi : (q.left i).2.val < 6
  · have hc : 4 ∣ avg q (fun i => z i + u₃ i + v₃ i) - 2 :=
      residue _ _ (fun k => (zuv _).2.1 ((block k).mpr hi))
    simp only [avg_add] at hc
    omega
  · have hc : 2 ∣ avg q (fun i => z i + u₃ i + v₃ i) - 1 :=
      residue _ _ (fun k => (zuv _).2.2 (by have := block k; omega))
    simp only [avg_add] at hc
    omega

end Zakharov.Edel

namespace Zakharov

theorem edel : 42 ≤ L 5 := by
  have h : Fintype.card (Fin 42) ≤ Fintype.card Edel.I := by simp [Edel.I]
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
  exact le_csSup (lBounded 5)
    (show 42 ∈ lSizes 5 from ⟨_,unit_reindex Edel.unit f⟩)

theorem five_of_geometry {T : Tables} (geo : Geometry)
    (faces : LargeFaces T) (ok : Checked T) : Stabilizes 5 :=
  five_of_inputs edel geo faces ok

assert_kernel_only Zakharov.edel
assert_kernel_only Zakharov.five_of_geometry

end Zakharov
