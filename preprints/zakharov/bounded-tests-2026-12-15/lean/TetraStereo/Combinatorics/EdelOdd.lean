import TetraStereo.ZakharovEdel

/-!
# Edel's 42 labels modulo any odd integer

For an odd length and an integral mean, any row in {-1,0,1} that uses
at most two symbols must be constant. An all-zero row of means is
excluded by the input congruences. These are direct modular checks on
Edel's construction, independent of the eventual-reduction theorem.
-/

namespace Zakharov.Edel.Modular
open Finset EmptySimplexPacking

variable {n : ℕ} {f : Fin n → I} {u : Row I}

private def Constant (f : Fin n → I) (u : Row I) :=
  ∀ i j, u (f i) = u (f j)

private def Valid (f : Fin n → I) (u : Row I) :=
  ((n : ℤ) ∣ ∑ i, u (f i)) ∧ ∀ i, -1 ≤ u (f i) ∧ u (f i) ≤ 1

private theorem peak (h : Valid f u) (hn : ∑ i, u (f i) ≠ 0) :
    (∀ i, u (f i) = -1) ∨ (∀ i, u (f i) = 1) := by
  obtain ⟨⟨a,ha⟩,hb⟩ := h
  have hne : a ≠ 0 := by
    intro e
    apply hn
    rw [ha,e,mul_zero]
  by_cases neg : a < 0
  · left
    by_contra! no
    obtain ⟨i,hi⟩ := no
    have hl : ∑ _ : Fin n, (-1:ℤ) < ∑ j, u (f j) :=
      sum_lt_sum (fun j _ => (hb j).1) ⟨i,mem_univ _, by have := hb i; omega⟩
    simp only [ha,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hl
    exact hl.not_ge (mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _))
  · right
    by_contra! no
    obtain ⟨i,hi⟩ := no
    have hl : ∑ j, u (f j) < ∑ _ : Fin n, (1:ℤ) :=
      sum_lt_sum (fun j _ => (hb j).2) ⟨i,mem_univ _, by have := hb i; omega⟩
    simp only [ha,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hl
    exact hl.not_ge (mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _))

private theorem residue (r m : ℤ) (h : ∀ i, (u (f i) - r) % m = 0)
    (hz : ∑ i, u (f i) = 0) : m ∣ 0 - (n : ℤ) * r := by
  have hd : m ∣ ∑ i, (u (f i) - r) :=
    dvd_sum fun i _ => Int.dvd_of_emod_eq_zero (h i)
  simpa only [sum_sub_distrib, hz, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using hd

private theorem two (ho : n % 2 = 1) (h : Valid f u) (a b : ℤ)
    (hb : ∀ i, u (f i) = a ∨ u (f i) = b) : Constant f u := by
  by_cases hz : ∑ i, u (f i) = 0
  · by_cases pos : ∀ i, 0 ≤ u (f i)
    · have eq := (sum_eq_zero_iff_of_nonneg (fun i _ => pos i)).mp hz
      exact fun i j => (eq i (mem_univ _)).trans (eq j (mem_univ _)).symm
    by_cases neg : ∀ i, u (f i) ≤ 0
    · have eq := (sum_eq_zero_iff_of_nonpos (fun i _ => neg i)).mp hz
      exact fun i j => (eq i (mem_univ _)).trans (eq j (mem_univ _)).symm
    push_neg at pos neg
    obtain ⟨i,hi⟩ := pos
    obtain ⟨j,hj⟩ := neg
    have hodd : ∀ k, (u (f k) - 1) % 2 = 0 := by
      intro k
      have := hb i
      have := hb j
      have := hb k
      have := h.2 k
      omega
    have := residue 1 2 hodd hz
    omega
  · intro i j
    rcases peak h hz with h|h <;> exact (h i).trans (h j).symm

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

private theorem fixed_labels (ho : n % 2 = 1) (hx : Valid f x) (hy : Valid f y)
    (hz : Constant f z) (hu : Constant f u₃) (hv : Constant f v₃) : ∀ i j, f i = f j := by
  intro i j
  have hb (k l) : (f k).2 = (f l).2 :=
    identify _ _ (hz k l) (hu k l) (hv k l)
  have fy : Constant f y := by
    by_cases h : (f i).2.val < 6
    · apply two ho hy 0 1
      intro k
      exact (xy _).2.2.2.2.2.2.2.1 (by rw [hb k i]; exact h)
    · apply two ho hy 0 (-1)
      intro k
      exact (xy _).2.2.2.2.2.2.2.2.1 (by rw [hb k i]; omega)
  have hk (k) : x (f k) = 0 ↔ x (f i) = 0 := by
    have h := fy k i
    unfold y at h
    rw [hb k i] at h
    exact x_pair (f k).1 (f i).1 (f i).2 h
  have he : x (f i) = x (f j) := by
    by_cases h : x (f i) = 0
    · exact h.trans ((hk j).mpr h).symm
    · apply two ho hx (-1) 1 _ i j
      intro k
      have := mt (hk k).mp h
      have := xy (f k)
      omega
  refine Prod.ext (Fin.ext ?_) (hb i j)
  unfold x at he
  omega

private theorem block_two (ho : n % 2 = 1) (hx : Valid f x) (hy : Valid f y)
    (h : (∑ i, x (f i)) ≠ 0 ∨ (∑ i, y (f i)) ≠ 0) : Constant f x ∧ Constant f y := by
  rcases h with h|h
  · have H := peak hx h
    constructor
    · intro i j
      rcases H with H|H <;> exact (H i).trans (H j).symm
    · apply two ho hy (-1) 0
      intro i
      exact (xy _).2.2.2.2.1 (by rcases H with H|H <;> have := H i <;> omega)
  · have H := peak hy h
    constructor
    · rcases H with H|H
      · exact two ho hx (-1) 1 fun i => (xy _).2.2.2.2.2.1 (H i)
      · exact fun i j => ((xy _).2.2.2.2.2.2.1 (H i)).trans
          ((xy _).2.2.2.2.2.2.1 (H j)).symm
    · intro i j
      rcases H with H|H <;> exact (H i).trans (H j).symm

private theorem block_three (ho : n % 2 = 1) (hz : Valid f z) (hu : Valid f u₃) (hv : Valid f v₃)
    (h : (∑ i, z (f i)) ≠ 0 ∨ (∑ i, u₃ (f i)) ≠ 0 ∨ (∑ i, v₃ (f i)) ≠ 0) :
    Constant f z ∧ Constant f u₃ ∧ Constant f v₃ := by
  have same : ∃ b : ℤ, ∀ i, (z (f i) = 0 ∨ z (f i) = b) ∧
      (u₃ (f i) = 0 ∨ u₃ (f i) = b) ∧
      (v₃ (f i) = 0 ∨ v₃ (f i) = b) := by
    rcases h with h|h|h
    · rcases peak hz h with e|e
      · exact ⟨-1,fun i => ((zuv _).1.resolve_left (by have := e i; omega))⟩
      · exact ⟨1,fun i => ((zuv _).1.resolve_right (by have := e i; omega))⟩
    · rcases peak hu h with e|e
      · exact ⟨-1,fun i => ((zuv _).1.resolve_left (by have := e i; omega))⟩
      · exact ⟨1,fun i => ((zuv _).1.resolve_right (by have := e i; omega))⟩
    · rcases peak hv h with e|e
      · exact ⟨-1,fun i => ((zuv _).1.resolve_left (by have := e i; omega))⟩
      · exact ⟨1,fun i => ((zuv _).1.resolve_right (by have := e i; omega))⟩
  obtain ⟨b,hb⟩ := same
  exact ⟨two ho hz 0 b (fun i => (hb i).1),two ho hu 0 b (fun i => (hb i).2.1),
    two ho hv 0 b (fun i => (hb i).2.2)⟩


theorem hollow (ho : n % 2 = 1) : Hollow n (reduce n coords) := by
  intro f hs i j
  have div (k : Fin 5) : (n : ℤ) ∣ ∑ l, coords (f l) k := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sum]
    simpa only [Pi.zero_apply, Finset.sum_apply, reduce] using congrFun hs k
  have hx : Valid f x := ⟨div 0, fun _ => ⟨(xy _).1, (xy _).2.1⟩⟩
  have hy : Valid f y := ⟨div 1, fun _ => ⟨(xy _).2.2.1, (xy _).2.2.2.1⟩⟩
  have hz : Valid f z := ⟨div 2, fun l => by have := (zuv (f l)).1; omega⟩
  have hu : Valid f u₃ := ⟨div 3, fun l => by have := (zuv (f l)).1; omega⟩
  have hv : Valid f v₃ := ⟨div 4, fun l => by have := (zuv (f l)).1; omega⟩
  by_cases h : (∑ k, z (f k)) ≠ 0 ∨ (∑ k, u₃ (f k)) ≠ 0 ∨ (∑ k, v₃ (f k)) ≠ 0
  · obtain ⟨fz,fu,fv⟩ := block_three ho hz hu hv h
    exact fixed_labels ho hx hy fz fu fv i j
  push_neg at h
  obtain ⟨h₁,h₂,h₃⟩ := h
  have hxy : (∑ k, x (f k)) ≠ 0 ∨ (∑ k, y (f k)) ≠ 0 := by
    by_contra! hn
    have := residue (f := f) (u := fun l => x l + y l + z l + u₃ l + v₃ l) 1 2
      (fun k => (xy _).2.2.2.2.2.2.2.2.2)
      (by simp only [sum_add_distrib,hn.1,hn.2,h₁,h₂,h₃,add_zero])
    omega
  obtain ⟨fx,fy⟩ := block_two ho hx hy hxy
  have block (k) : (f k).2.val < 6 ↔ (f i).2.val < 6 := by
    have he := fx k i
    have he' := fy k i
    unfold x at he
    have eq : (f k).1 = (f i).1 := Fin.ext (by omega)
    unfold y at he'
    rw [eq] at he'
    split_ifs at he' <;> omega
  have middle : (∑ k, (z (f k) + u₃ (f k) + v₃ (f k))) = 0 := by
    simp only [sum_add_distrib,h₁,h₂,h₃,add_zero]
  by_cases hi : (f i).2.val < 6
  · have := residue (f := f) (u := fun l => z l + u₃ l + v₃ l) 2 4
      (fun k => (zuv _).2.1 ((block k).mpr hi)) middle
    omega
  · have := residue (f := f) (u := fun l => z l + u₃ l + v₃ l) 1 2
      (fun k => (zuv _).2.2 (by have := block k; omega)) middle
    omega

theorem labels (ho : n % 2 = 1) : 42 ∈ wSizes n 5 := by
  have h : Fintype.card (Fin 42) ≤ Fintype.card I := by simp [I]
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le h
  exact ⟨reduce n coords ∘ g, fun f hz i j => g.injective (hollow ho (g ∘ f) hz i j)⟩

/-- For a prime modulus the cutoff 3 for this lower bound is optimal. -/
theorem prime_bound (hp : n.Prime) : 42 ≤ weak n 5 ↔ 3 ≤ n := by
  constructor
  · intro h
    rcases hp.eq_two_or_odd with e|e
    · subst n
      obtain ⟨v,hv⟩ := weakAttained hp 5
      have inj := hollow_injective (show 2 ≤ 2 from le_rfl)
        (fun a : Fin 5 → ZMod 2 => by
          funext k
          rw [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]) hv
      have bound := Fintype.card_le_of_injective v inj
      simp only [Fintype.card_fin, Fintype.card_fun, ZMod.card] at bound
      omega
    · have := hp.two_le
      omega
  · intro h
    exact le_csSup (wBounded hp 5) (labels (hp.eq_two_or_odd.resolve_left (by omega)))

assert_kernel_only hollow
assert_kernel_only labels
assert_kernel_only prime_bound
#print axioms Zakharov.Edel.Modular.prime_bound

end Zakharov.Edel.Modular
