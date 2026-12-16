import TetraStereo.Combinatorics.LeapCodeSharp

/-!
# Classification at the first disappearance of a balanced cut

If each side has at least three primes, no third oversized row fits the
deficit. The two oversized rows and their two common primes determine
every row and both lost cuts.
-/

namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.LeapCode

open Finset Nat

variable {n q u v : ℕ} {W B C P : Finset ℕ}

theorem small_meet (b : B.card = q+1) (c : C.card = q+1) (ne : B ≠ C) :
    (B.powersetCard q ∩ C.powersetCard q).card ≤ 1 := by
  have sub : B.powersetCard q ∩ C.powersetCard q ⊆ (B ∩ C).powersetCard q := by
    intro P hp
    obtain ⟨x,y⟩ := mem_inter.mp hp
    obtain ⟨s,z⟩ := mem_powersetCard.mp x
    exact mem_powersetCard.mpr ⟨subset_inter s (mem_powersetCard.mp y).1,z⟩
  have m : (B ∩ C).card ≤ q := by
    by_contra! h
    have x : B ∩ C = B := eq_of_subset_of_card_le inter_subset_left (by omega)
    have y : B ∩ C = C := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact ne (x.symm.trans y)
  have h := Nat.choose_le_choose q m
  rw [Nat.choose_self] at h
  exact (card_le_card sub).trans (by rw [card_powersetCard]; exact h)

theorem loss_shape [NeZero n] (hn : 3 ≤ n) (w : n.primeFactors.card = 2*q)
    (pos : 2 < q) {S : Finset ℕ} (h : MinimalFailure n q S)
    (near : n.primeFactors.card.choose q ≤ S.card + 2*q)
    (loss : ¬ Complete n.primeFactors q (S.image (missed n))) :
    ∃ B C, B.card = q+1 ∧ C.card = q+1 ∧ B ∪ C = n.primeFactors ∧
      S.image (missed n) = pairRows n.primeFactors q B C := by
  have hq : q ≤ n.primeFactors.card := by omega
  have pq : 1 < q := by omega
  obtain ⟨size,k,hk,j,hj,b,c,t⟩ := loss_structure hn w pq h
    (by rw [threshold_large pos]; exact near) loss
  refine ⟨_,_,b,c,t,eq_of_subset_of_card_le ?_ ?_⟩
  · intro D hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    by_cases ik : i = k
    · subst i; exact mem_insert_self _ _
    by_cases ij : i = j
    · subst i; exact mem_insert_of_mem (mem_insert_self _ _)
    have sz : (missed n i).card = q := by
      have := size_floor hn hq h hi
      have := size_cap hn hq h pq near hi
      by_contra ne
      have d : (missed n i).card = q+1 := by omega
      have db := small_meet d b (fun e => ik (missed_inj hn hq h hi hk e))
      have dc := small_meet d c (fun e => ij (missed_inj hn hq h hi hj e))
      let X := (missed n i).powersetCard q
      let Y := (missed n k).powersetCard q ∪ (missed n j).powersetCard q
      have cap : (X ∩ Y).card ≤ 2 := by
        unfold Y
        rw [inter_union_distrib_left]
        exact (card_union_le _ _).trans (Nat.add_le_add db dc)
      have bound := group_cost hn hq h (show ({i,k,j} : Finset ℕ) ⊆ S by
        intro r hr
        simp only [mem_insert,mem_singleton] at hr
        rcases hr with rfl|rfl|rfl <;> assumption)
      rw [biUnion_insert,biUnion_insert,singleton_biUnion] at bound
      have tri : ({i,k,j} : Finset ℕ).card ≤ 3 :=
        (card_insert_le _ _).trans (Nat.add_le_add_right
          (by have := card_pair_eq_one_or_two (a := k) (b := j); omega) _)
      change S.card + (X ∪ Y).card ≤ _ at bound
      have sx : X.card = q+1 := by unfold X; rw [card_powersetCard,d,choose_succ_self_right]
      have sy : Y.card = threshold q + 2 := covering_cost pq w b c t
      have := card_union_add_card_inter X Y
      omega
    obtain ⟨P,_,s,u⟩ := private_row hn hq h hi
    refine mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mpr
      ⟨mem_powersetCard.mpr ⟨filter_subset _ _,sz⟩,fun z => ?_⟩))
    rcases mem_union.mp z with e|e
    · exact ik (u _ hk (s.trans (mem_powersetCard.mp e).1)).symm
    exact ij (u _ hj (s.trans (mem_powersetCard.mp e).1)).symm
  rw [card_image_iff.mpr (missed_inj hn hq h)]
  have := pair_size pq w b c t
  omega

theorem erase_layer (w : B ⊆ W) (b : B.card = q+1) (x : v ∈ B) :
    B.erase v ∈ W.powersetCard q :=
  mem_powersetCard.mpr ⟨(erase_subset _ _).trans w, by rw [card_erase_of_mem x,b]; omega⟩

theorem missing_side (b : B.card = q+1) (c : C.card = q+1) (hp : P ∈ W.powersetCard q) :
    P ∉ pairRows W q B C ↔ P ⊆ B ∨ P ⊆ C := by
  have x := (mem_powersetCard.mp hp).2
  have ne : P ≠ B := by intro e; rw [e] at x; omega
  have nf : P ≠ C := by intro e; rw [e] at x; omega
  simp [pairRows,ne,nf,hp,mem_powersetCard,x]
  tauto

theorem side_erase (w : W.card = 2*q) (b : B.card = q+1) (c : C.card = q+1)
    (hp : P ∈ W.powersetCard q) (pu : u ∈ P) (vb : v ∈ B) (vc : v ∈ C)
    (uv : u ≠ v) (cu : u ∈ C) (pb : P ⊆ B) (pc : W \ P ⊆ C) : P = B.erase v := by
  have sz := (mem_powersetCard.mp (complement_layer w hp)).2
  have eq : W \ P = C.erase u := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_erase_of_mem cu,c,sz]; omega)
    intro x hx
    exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hx).2 (e ▸ pu),pc hx⟩
  have nv : v ∉ P := (mem_sdiff.mp (show v ∈ W \ P by
    rw [eq]; exact mem_erase.mpr ⟨uv.symm,vc⟩)).2
  refine eq_of_subset_of_card_le ?_ (by
    rw [card_erase_of_mem vb,b,(mem_powersetCard.mp hp).2]; omega)
  intro x hx
  exact mem_erase.mpr ⟨fun e => nv (e ▸ hx),pb hx⟩

theorem lost_pair (pos : 1 < q) (w : W.card = 2*q) (b : B.card = q+1)
    (c : C.card = q+1) (t : B ∪ C = W) (uv : u ≠ v) (m : B ∩ C = {u,v}) :
    let R := cuts W q (pairRows W q B C) u
    full W q u = insert (B.erase v) (insert (C.erase v) R) ∧
      B.erase v ≠ C.erase v ∧ B.erase v ∉ R ∧ C.erase v ∉ R := by
  have bn : B ⊆ W := t ▸ subset_union_left
  have cn : C ⊆ W := t ▸ subset_union_right
  obtain ⟨ub,uc⟩ := mem_inter.mp (show u ∈ B ∩ C by rw [m]; simp)
  obtain ⟨vb,vc⟩ := mem_inter.mp (show v ∈ B ∩ C by rw [m]; simp)
  have x := erase_layer bn b vb
  have y := erase_layer cn c vc
  have nx : W \ B.erase v ⊆ C := by
    intro r hr
    obtain ⟨z,no⟩ := mem_sdiff.mp hr
    rw [← t] at z
    rcases mem_union.mp z with a|a
    · by_cases e : r = v
      · exact e ▸ vc
      exact (no (mem_erase.mpr ⟨e,a⟩)).elim
    exact a
  have ny : W \ C.erase v ⊆ B := by
    intro r hr
    obtain ⟨z,no⟩ := mem_sdiff.mp hr
    rw [← t] at z
    rcases mem_union.mp z with a|a
    · exact a
    by_cases e : r = v
    · exact e ▸ vb
    exact (no (mem_erase.mpr ⟨e,a⟩)).elim
  have no {P : Finset ℕ} (hp : P ∈ W.powersetCard q) (s : P ⊆ B ∨ P ⊆ C)
      (l : W \ P ⊆ B ∨ W \ P ⊆ C) : P ∉ cuts W q (pairRows W q B C) u :=
    fun e => (mem_filter.mp e).2.2.elim ((missing_side b c hp).mpr s)
      ((missing_side b c (complement_layer w hp)).mpr l)
  refine ⟨?_,?_,no x (Or.inl (erase_subset _ _)) (Or.inr nx),
    no y (Or.inr (erase_subset _ _)) (Or.inl ny)⟩
  · ext D
    constructor
    · intro hd
      obtain ⟨hp,pu⟩ := mem_filter.mp hd
      by_cases z : D ∈ pairRows W q B C ∨ W \ D ∈ pairRows W q B C
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hp,pu,z⟩))
      obtain ⟨l,r⟩ := not_or.mp z
      have excess {A : Finset ℕ} (sz : A.card = q+1) (s : D ⊆ A) (j : W \ D ⊆ A) : False := by
        have := card_le_card (union_subset s j)
        rw [union_sdiff_of_subset (mem_powersetCard.mp hp).1] at this
        omega
      rcases (missing_side b c hp).mp l with e|e <;>
        rcases (missing_side b c (complement_layer w hp)).mp r with f|f
      · exact (excess b e f).elim
      · exact mem_insert.mpr (Or.inl (side_erase w b c hp pu vb vc uv uc e f))
      · exact mem_insert_of_mem (mem_insert.mpr (Or.inl (side_erase w c b hp pu vc vb uv ub e f)))
      exact (excess c e f).elim
    intro hd
    rcases mem_insert.mp hd with rfl|e
    · exact mem_filter.mpr ⟨x,mem_erase.mpr ⟨uv,ub⟩⟩
    rcases mem_insert.mp e with rfl|f
    · exact mem_filter.mpr ⟨y,mem_erase.mpr ⟨uv,uc⟩⟩
    exact mem_filter.mpr ⟨(mem_filter.mp f).1,(mem_filter.mp f).2.1⟩
  intro eq
  have same : B = C := by
    calc
      B = insert v (B.erase v) := (insert_erase vb).symm
      _ = C := by rw [eq,insert_erase vc]
  rw [same,union_idempotent] at t
  rw [t,w] at c
  omega

assert_kernel_only small_meet
assert_kernel_only loss_shape
assert_kernel_only erase_layer
assert_kernel_only missing_side
assert_kernel_only side_erase
assert_kernel_only lost_pair

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.LeapCode
