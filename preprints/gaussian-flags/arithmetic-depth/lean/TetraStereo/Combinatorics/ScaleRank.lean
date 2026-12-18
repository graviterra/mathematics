import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-! Rank loss on an ordered grading and the three-flag transport.
    All dimensions and matrices are finite. No probability model is assumed. -/
namespace Graviterra.ScaleRank
open Matrix Module
noncomputable section
variable {ι α β γ : Type*} [Fintype ι]
abbrev Mat (ι : Type*) := Matrix ι ι ℚ

def cut [DecidableEq α] (a : ι → α) (M : Mat ι) : Mat ι :=
  Matrix.of fun i j => if a i = a j then M i j else 0

def Down [LinearOrder α] (a : ι → α) (M : Mat ι) : Prop :=
  ∀ i j, M i j ≠ 0 → a i ≤ a j

omit [Fintype ι] in
/-- Project a putative dependence onto the highest occupied layer. -/
theorem liftColumns [LinearOrder α] (a : ι → α) (M : Mat ι) (h : Down a M)
    {κ : Type*} [Fintype κ] (f : κ → ι)
    (ind : LinearIndependent ℚ ((cut a M).col ∘ f)) :
    LinearIndependent ℚ (M.col ∘ f) := by
  classical
  rw [Fintype.linearIndependent_iff] at ind ⊢
  intro u hu j
  by_contra hj
  let s := Finset.univ.filter fun k => u k ≠ 0
  obtain ⟨p,hp,hm⟩ := Finset.exists_max_image s (a ∘ f)
    ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  let v := fun k => if a (f k) = a (f p) then u k else 0
  have hv : ∑ k, v k • ((cut a M).col ∘ f) k = 0 := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, col_apply,
      Pi.zero_apply, smul_eq_mul, cut, of_apply]
    by_cases hi : a i = a (f p)
    · have he := congrFun hu i
      simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, col_apply,
        Pi.zero_apply, smul_eq_mul] at he
      refine Eq.trans (Finset.sum_congr rfl ?_) he
      intro k _
      by_cases hk : a (f k) = a (f p)
      · simp [v,hk,hi]
      by_cases hz : u k = 0
      · simp [v,hz]
      have hb : a (f k) ≤ a (f p) :=
        hm k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)
      have hn : M i (f k) = 0 := by
        by_contra ne
        exact hk (le_antisymm hb (hi ▸ h i (f k) ne))
      simp [hn]
    · apply Finset.sum_eq_zero
      intro k _
      by_cases hk : a (f k) = a (f p) <;> simp [v,hk,hi]
  exact (Finset.mem_filter.mp hp).2 (by simpa [v] using ind v hv p)

theorem cutRank [LinearOrder α] (a : ι → α) (M : Mat ι) (h : Down a M) :
    (cut a M).rank ≤ M.rank := by
  classical
  obtain ⟨κ,f,hf,hspan,hind⟩ := exists_linearIndependent' ℚ (cut a M).col
  letI := Fintype.ofInjective f hf
  rw [rank_eq_finrank_span_cols, ← hspan, finrank_span_eq_card hind,
      rank_eq_finrank_span_cols, ← finrank_span_eq_card (liftColumns a M h f hind)]
  exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _))

theorem cutProd [LinearOrder α] (a : ι → α) {M N : Mat ι}
    (hm : Down a M) (hn : Down a N) :
    cut a (M*N) = cut a M * cut a N := by
  ext i j
  simp only [cut, of_apply, mul_apply]
  by_cases e : a i = a j
  · rw [if_pos e]
    apply Finset.sum_congr rfl
    intro k _
    by_cases m : M i k = 0
    · simp [m]
    by_cases n : N k j = 0
    · simp [n]
    have eg := le_antisymm (hm i k m) (le_trans (hn k j n) e.ge)
    rw [if_pos eg, if_pos (eg.symm.trans e)]
  · rw [if_neg e]
    symm
    apply Finset.sum_eq_zero
    intro k _
    by_cases b : a i = a k
    · rw [if_neg (show a k ≠ a j from fun h => e (b.trans h)),mul_zero]
    simp [b]

theorem cutRight [DecidableEq α] (a : ι → α) (M N : Mat ι)
    (h : ∀ i j, N i j ≠ 0 → a i = a j) :
    cut a (M*N) = cut a M * N := by
  ext i j
  simp only [cut, of_apply, mul_apply]
  by_cases e : a i = a j
  · rw [if_pos e]
    apply Finset.sum_congr rfl
    intro k _
    by_cases b : N k j = 0
    · simp [b]
    rw [if_pos (e.trans (h k j b).symm)]
  · rw [if_neg e]
    symm
    apply Finset.sum_eq_zero
    intro k _
    by_cases b : N k j = 0
    · simp [b]
    rw [if_neg (show a i ≠ a k from fun f => e (f.trans (h k j b))),zero_mul]

omit [Fintype ι] in
theorem support [DecidableEq α] (a : ι → α) (M : Mat ι) :
    ∀ i j, cut a M i j ≠ 0 → a i = a j := by
  intro i j h
  by_contra he
  simp [cut,he] at h

variable [DecidableEq ι]
omit [Fintype ι] in
theorem cutOne [DecidableEq α] (a : ι → α) : cut a (1 : Mat ι) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [cut,one_apply,h]

theorem cutSq [LinearOrder α] (a : ι → α) {Z : Mat ι} (hz : Down a Z) (sq : Z*Z = 1) :
    cut a Z * cut a Z = 1 := by
  rw [← cutProd a hz hz, sq, cutOne]

/-- The spectator label can be arbitrary provided the exact diagonal fixes it. -/
theorem canonical [LinearOrder α] [DecidableEq β] [DecidableEq γ]
    (a : ι → α) (i : ι → β) (j : ι → γ) (Z : Mat ι) (hz : Down a Z) (sq : Z*Z = 1)
    (hi : ∀ x y, cut a Z x y ≠ 0 → i x = i y)
    (hj : ∀ x y, cut a Z x y ≠ 0 → j x = j y) :
    (cut i Z - cut j Z).rank =
    (cut i (Z * cut a Z) - cut j (Z * cut a Z)).rank := by
  rw [cutRight i Z _ hi, cutRight j Z _ hj, ← sub_mul]
  have hh := rank_mul_le_left ((cut i Z - cut j Z) * cut a Z) (cut a Z)
  rw [mul_assoc, cutSq a hz sq, mul_one] at hh
  exact le_antisymm hh (rank_mul_le_left _ _)

omit [DecidableEq ι] in
theorem plus (A B : Mat ι) : (A+B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

omit [DecidableEq ι] in
theorem minus (A B : Mat ι) : (A-B).rank ≤ A.rank + B.rank := by
  rw [sub_eq_add_neg]
  have ee : (-B).rank = B.rank := by
    unfold Matrix.rank
    have hneg : (-B).mulVecLin = -B.mulVecLin := by ext x y; simp
    rw [hneg,LinearMap.range_neg]
  exact (plus A (-B)).trans (by rw [ee])

/-- A common column support suffices for the narrow boundary strip. -/
theorem pay (A : Mat ι) (p : ι → Prop) [DecidablePred p]
    (h : ∀ x y, ¬ p y → A x y = 0) :
    A.rank ≤ Fintype.card {y // p y} := by
  let d : ι → ℚ := fun y => if p y then 1 else 0
  have e : A * diagonal d = A := by
    ext x y
    rw [mul_diagonal]
    by_cases hy : p y <;> simp [d,hy]; exact (h x y hy).symm
  have b := rank_mul_le_right A (diagonal d)
  rw [e,rank_diagonal] at b
  have ee : (fun y => d y ≠ 0) = p := by funext i; simp [d]
  exact b.trans_eq (Fintype.card_congr (Equiv.cast (congrArg Subtype ee)))

/-- An arbitrary triangular completion R of the visible entries pays
twice its rank. Entries on unobserved blocks are wholly unrestricted
apart from triangularity in the two displayed orders. -/
theorem hole [LinearOrder β] [LinearOrder γ]
    (i : ι → β) (j : ι → γ) (M R : Mat ι) (hi : Down i R) (hj : Down j R)
    (p : ι → Prop) [DecidablePred p]
    (h : ∀ x y, ¬ p y → M x y ≠ R x y → (i x = i y ↔ j x = j y)) :
    (cut i M - cut j M).rank ≤ 2 * R.rank + Fintype.card {y // p y} := by
  let A := cut i M - cut j M
  let B := cut i R - cut j R
  have e : (A-B).rank ≤ Fintype.card {y // p y} := by
    apply pay
    intro x y hy
    by_cases eq : M x y = R x y
    · simp [A,B,cut,eq]
    simp [A,B,cut,h x y hy eq]
  have b : B.rank ≤ 2 * R.rank := by
    rw [two_mul]
    exact (minus _ _).trans (Nat.add_le_add (cutRank _ _ hi) (cutRank _ _ hj))
  have ab := plus B (A-B)
  rw [add_sub_cancel] at ab
  exact ab.trans (Nat.add_le_add b e)


omit [DecidableEq ι] in
theorem prodDown [LinearOrder α] {a : ι → α} {M N : Mat ι}
    (hm : Down a M) (hn : Down a N) : Down a (M*N) := by
  intro i j h
  by_contra he
  apply h
  rw [mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases b : M i k = 0
  · simp [b]
  by_cases c : N k j = 0
  · simp [c]
  exact (he ((hm i k b).trans (hn k j c))).elim

omit [Fintype ι] [DecidableEq ι] in
theorem subDown [LinearOrder α] {a : ι → α} {M N : Mat ι}
    (hm : Down a M) (hn : Down a N) : Down a (M-N) := by
  intro i j h
  by_contra he
  exact h (by simp [show M i j = 0 from Classical.byContradiction fun z => he (hm i j z),
                    show N i j = 0 from Classical.byContradiction fun z => he (hn i j z)])

omit [DecidableEq ι] in
theorem fullRight (M N : Mat ι) (h : Fintype.card ι ≤ N.rank) :
    (M*N).rank = M.rank := by
  have top : LinearMap.range N.mulVecLin = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top, finrank_fintype_fun_eq_card]
    exact h
  rw [rank,mulVecLin_mul,LinearMap.range_comp_of_range_eq_top _ top,← rank]

theorem doubleFull [LinearOrder α] (a : ι → α) {Z : Mat ι} (hz : Down a Z) (sq : Z*Z = 1) :
    Fintype.card ι ≤ (Z + cut a Z).rank := by
  have h : Down a (Z + cut a Z) := by
    intro i j he
    by_cases e : a i = a j
    · exact e.le
    apply hz
    simpa [cut,e] using he
  have eq : cut a (Z + cut a Z) = cut a Z + cut a Z := by
    ext i j
    by_cases b : a i = a j <;> simp [cut,b]
  apply le_trans _ (cutRank _ _ h)
  rw [eq]
  have hh := rank_mul_le_left (cut a Z + cut a Z) ((1/2 : ℚ) • cut a Z)
  rw [Matrix.mul_smul,add_mul,cutSq a hz sq,← two_smul ℚ,smul_smul] at hh
  norm_num [rank_one] at hh
  exact hh

def diff (M N : Mat ι) := M*N - N*M

omit [DecidableEq ι] in
theorem splitDiff (X Y T : Mat ι) :
    (diff (X*Y) T).rank ≤ (diff X T).rank + (diff Y T).rank := by
  have eq : diff (X*Y) T = diff X T * Y + X * diff Y T := by
    simp only [diff,sub_mul,mul_sub,mul_assoc]
    abel
  rw [eq]
  exact (plus _ _).trans (Nat.add_le_add (rank_mul_le_left _ _) (rank_mul_le_right _ _))

omit [DecidableEq ι] in
theorem perturb (X M N : Mat ι) :
    (diff X M).rank ≤ (diff X N).rank + 2 * (M-N).rank := by
  have eq : diff X M = diff X N + diff X (M-N) := by
    simp only [diff,mul_sub,sub_mul]
    abel
  rw [eq,two_mul]
  exact (plus _ _).trans (Nat.add_le_add le_rfl ((minus _ _).trans
    (Nat.add_le_add (rank_mul_le_right _ _) (rank_mul_le_left _ _))))

omit [DecidableEq ι] in
theorem swapPerturb (X Y M : Mat ι) :
    (diff X M).rank ≤ (diff Y M).rank + 2 * (X-Y).rank := by
  have eq : diff X M = diff Y M + diff (X-Y) M := by
    simp only [diff,mul_sub,sub_mul]
    abel
  rw [eq,two_mul]
  exact (plus _ _).trans (Nat.add_le_add le_rfl ((minus _ _).trans
    (Nat.add_le_add (rank_mul_le_left _ _) (rank_mul_le_right _ _))))

omit [DecidableEq ι] in
theorem cutDiff [LinearOrder α] (a : ι → α) {Z : Mat ι} (hz : Down a Z)
    (X : Mat ι) (e : X*Z = Z*X) :
    (diff X (cut a Z)).rank ≤ 4 * (X - cut a X).rank := by
  let T := cut a X
  have ht : Down a T := fun i j h => (support a X i j h).le
  have eq : cut a (diff T Z) = diff T (cut a Z) := by
    have he : cut a T = T := by
      ext i j
      by_cases b : a i = a j <;> simp [T,cut,b]
    have hs : ∀ P Q : Mat ι, cut a (P-Q) = cut a P - cut a Q := by
      intro P Q
      ext i j
      by_cases b : a i = a j <;> simp [cut,b]
    rw [diff,hs,cutProd a ht hz,cutProd a hz ht,he,diff]
  have r := cutRank a (diff T Z) (subDown (prodDown ht hz) (prodDown hz ht))
  rw [eq] at r
  have he : diff T Z = Z * (X-T) - (X-T) * Z := by
    simp only [diff,mul_sub,sub_mul,e]
    abel
  have hsmall : (diff T Z).rank ≤ 2 * (X-T).rank := by
    rw [he,two_mul]
    exact (minus _ _).trans (Nat.add_le_add (rank_mul_le_right _ _) (rank_mul_le_left _ _))
  have hfin := swapPerturb X T (cut a Z)
  change (diff X (cut a Z)).rank ≤ 4 * (X-T).rank
  omega

theorem commutator [LinearOrder α] [LinearOrder β]
    (i : ι → α) (j : ι → β) (X Y Z : Mat ι)
    (hi : Down i Z) (hj : Down j Z) (sq : Z*Z = 1)
    (word : Z = X*Y*(X*Y)) (xz : X*Z = Z*X)
    (ya : Y * cut i Z = cut i Z * Y) :
    (Z - cut i Z).rank ≤ 4 * (cut i Z - cut j Z).rank + 8 * (X-cut j X).rank := by
  let A := cut i Z
  have first : (Z-A).rank = (diff Z A).rank := by
    have e : (Z-A)*(Z+A) = diff Z A := by
      rw [sub_mul,mul_add,mul_add,sq,show A*A = 1 from cutSq i hi sq,diff]
      abel
    rw [← e,fullRight _ _ (doubleFull i hi sq)]
  have h := splitDiff (X*Y) (X*Y) A
  rw [← word,← first] at h
  have k := splitDiff X Y A
  have z : diff Y A = 0 := sub_eq_zero.mpr ya
  rw [z,rank_zero] at k
  have f := perturb X A (cut j Z)
  have g := cutDiff j hj X xz
  change (Z-A).rank ≤ 4 * (A - cut j Z).rank + 8 * (X-cut j X).rank
  omega


abbrev Space (ι : Type*) := Submodule ℚ (ι → ℚ)

/-- On entering P from Q, count directions that Z takes out of P,
even after compensation by Q. -/
def lost (Z : Mat ι) (P Q : Space ι) : ℕ :=
  finrank ℚ P - finrank ℚ ↥(Q ⊔ (P ⊓ P.comap Z.mulVecLin))

omit [DecidableEq ι] in
theorem increment (Z : Mat ι) (K P Q : Space ι)
    (hq : Q ≤ P) (hk : K ⊓ P ≤ P.comap Z.mulVecLin) :
    lost Z P Q + (finrank ℚ Q - finrank ℚ ↥(K ⊓ Q)) ≤
      finrank ℚ P - finrank ℚ ↥(K ⊓ P) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (K ⊓ P) Q
  rw [inf_assoc,inf_eq_right.mpr hq] at h
  have l := Submodule.finrank_mono (show K ⊓ P ⊔ Q ≤ Q ⊔ (P ⊓ P.comap Z.mulVecLin)
    from sup_le ((le_inf inf_le_right hk).trans le_sup_right) le_sup_left)
  have u := Submodule.finrank_mono (show Q ⊔ (P ⊓ P.comap Z.mulVecLin) ≤ P from sup_le hq inf_le_left)
  have v := Submodule.finrank_mono (inf_le_right : K ⊓ Q ≤ Q)
  unfold lost
  omega

omit [DecidableEq ι] in
theorem movement (Z A : Mat ι) (P : ℕ → Space ι) (n : ℕ)
    (hm : Monotone P) (ht : P n = ⊤)
    (hp : ∀ k, ∀ v ∈ P k, A.mulVecLin v ∈ P k) :
    ∑ k ∈ Finset.range n, lost Z (P (k+1)) (P k) ≤ (Z-A).rank := by
  let K := LinearMap.ker (Z-A).mulVecLin
  have hk (k : ℕ) : K ⊓ P k ≤ (P k).comap Z.mulVecLin := by
    intro v hv
    have z : (Z-A).mulVecLin v = 0 := hv.1
    have he : Z.mulVecLin v = A.mulVecLin v := by
      apply sub_eq_zero.mp
      simpa only [Matrix.mulVecLin_apply, Matrix.sub_mulVec] using z
    exact Submodule.mem_comap.mpr (by rw [he]; exact hp k v hv.2)
  have b (m : ℕ) : ∑ k ∈ Finset.range m, lost Z (P (k+1)) (P k) ≤
      finrank ℚ (P m) - finrank ℚ ↥(K ⊓ P m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ,add_comm]
      exact (Nat.add_le_add le_rfl ih).trans (increment Z K _ _ (hm (Nat.le_succ m)) (hk _))
  have g := b n
  rw [ht,inf_top_eq,finrank_top] at g
  have rk : (Z-A).rank + finrank ℚ K = finrank ℚ (ι → ℚ) :=
    LinearMap.finrank_range_add_finrank_ker _
  omega

/-- Deterministic finite scale inequality. The ordered cuts P display i.
The approximation R must match the three-flag matrix only where the two
tests disagree outside the charged source columns. -/
theorem scale [LinearOrder α] [LinearOrder β] [LinearOrder γ]
    (a : ι → α) (i : ι → β) (j : ι → γ) (X Y Z R : Mat ι)
    (ha : Down a Z) (hi : Down i Z) (hj : Down j Z) (sq : Z*Z = 1)
    (word : Z = X*Y*(X*Y)) (xz : X*Z = Z*X)
    (ya : Y * cut i Z = cut i Z * Y)
    (si : ∀ x y, cut a Z x y ≠ 0 → i x = i y)
    (sj : ∀ x y, cut a Z x y ≠ 0 → j x = j y)
    (ri : Down i R) (rj : Down j R) (p : ι → Prop) [DecidablePred p]
    (h : ∀ x y, ¬ p y → (Z*cut a Z) x y ≠ R x y → (i x = i y ↔ j x = j y))
    (P : ℕ → Space ι) (n : ℕ) (hm : Monotone P) (ht : P n = ⊤)
    (hp : ∀ k, ∀ v ∈ P k, (cut i Z).mulVecLin v ∈ P k) :
    ∑ k ∈ Finset.range n, lost Z (P (k+1)) (P k) ≤
      8 * R.rank + 4 * Fintype.card {y // p y} + 8 * (X-cut j X).rank := by
  have b := movement Z (cut i Z) P n hm ht hp
  have c := commutator i j X Y Z hi hj sq word xz ya
  rw [canonical a i j Z ha sq si sj] at c
  have d := hole i j (Z * cut a Z) R ri rj p h
  omega

#print axioms cutRank
#print axioms canonical
#print axioms hole
#print axioms commutator
#print axioms movement
#print axioms scale
end
end Graviterra.ScaleRank
