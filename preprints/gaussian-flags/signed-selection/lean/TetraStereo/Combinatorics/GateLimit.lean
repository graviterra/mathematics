import TetraStereo.Combinatorics.PairProgram

/-!
# Three signed readings at the zero threshold

Choose the three signed input families before calling `grid`. Both signs use
the same closed upper test on their rational thresholds. Multiples refine
the entire mesh, including its two endpoints. Factorial meshes therefore
increase to the join of all rational rectangles passing the test.

No independence or distributional hypothesis enters this rank limit.
-/
namespace Graviterra.GateLimit
open RankForcing RankForcing.Table Filter Topology
variable {Λ : Type}

/-- Exact finite term for a three-copy median. All three joins are outside
the meets, so no distributivity of arbitrary subspaces is assumed. -/
def grid (X Y Z : ℚ → Term Λ 1) (m : ℕ) : Term Λ 1 :=
  meshJoin (fun i => meshJoin (fun j => meshJoin (fun k =>
    let p := (i:ℚ)/m
    let q := (j:ℚ)/m
    let r := (k:ℚ)/m
    if 0 ≤ p + q + r then .meet (X p) (.meet (Y q) (Z r)) else .zero 1)
    (meshIndices m)) (meshIndices m)) (meshIndices m)

private lemma rescale {m n : ℕ} (hn : 0 < n) (h : m ∣ n) (i : ℤ)
    (lo : -(n:ℤ)*m ≤ i) (hi : i ≤ (n:ℤ)*m) :
    ∃ j ∈ meshIndices n, (j:ℚ)/n = (i:ℚ)/m := by
  obtain ⟨k,rfl⟩ := h
  have hk : k ≠ 0 := by intro e; simp [e] at hn
  refine ⟨i*k,?_,?_⟩
  · rw [memMeshIndices,Finset.mem_Icc]
    push_cast at lo hi ⊢
    have h0 := Int.natCast_nonneg k
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_right lo h0]
    · nlinarith only [mul_le_mul_of_nonneg_right hi h0]
  · push_cast
    exact mul_div_mul_right _ _ (by exact_mod_cast hk : (k:ℚ) ≠ 0)

lemma liftIndex {m n : ℕ} (hn : 0 < n) (h : m ∣ n)
    {i : ℤ} (hi : i ∈ meshIndices m) :
    ∃ j ∈ meshIndices n, (j:ℚ)/n = (i:ℚ)/m := by
  rw [memMeshIndices,Finset.mem_Icc] at hi
  have le : (m:ℤ) ≤ n := by exact_mod_cast Nat.le_of_dvd hn h
  have b := mul_le_mul_of_nonneg_right le (Int.natCast_nonneg m)
  apply rescale hn h
  · nlinarith only [hi.1,b]
  · nlinarith only [hi.2,b]

private lemma capture (q : ℚ) :
    ∀ᶠ u : ℕ in atTop, ∃ i ∈ meshIndices u.factorial, (i:ℚ)/u.factorial = q := by
  filter_upwards [eventually_ge_atTop q.den,eventually_ge_atTop q.num.natAbs] with u h b
  have d := Nat.dvd_factorial q.den_pos h
  have bound : q.num.natAbs ≤ u.factorial * q.den :=
    (b.trans u.self_le_factorial).trans (Nat.le_mul_of_pos_right _ q.den_pos)
  have bd : (q.num.natAbs:ℤ) ≤ (u.factorial:ℤ) * q.den := by exact_mod_cast bound
  obtain ⟨i,hi,e⟩ := rescale (Nat.factorial_pos u) d q.num
    (by rw [neg_mul]; omega) (by omega)
  exact ⟨i,hi,e.trans q.num_div_den⟩

noncomputable section
variable (R : Term.Rules Λ Term.Valid)

private theorem botTerm : interpret R (.zero 1) = ⊥ :=
  Subtype.ext ((Term.universal R).seqTable.representation.bot 1)

private theorem joinTerm (x y : Term Λ 1) :
    interpret R (.join x y) = interpret R x ⊔ interpret R y :=
  Subtype.ext ((Term.universal R).seqTable.representation.sup
    ((Term.universal R).const x) ((Term.universal R).const y))

private theorem meetTerm (x y : Term Λ 1) :
    interpret R (.meet x y) = interpret R x ⊓ interpret R y :=
  Subtype.ext ((Term.universal R).seqTable.representation.inf
    ((Term.universal R).const x) ((Term.universal R).const y))

private theorem leJoin (f : ℤ → Term Λ 1) (is : List ℤ)
    (z : (Term.universal R).seqTable.family 1) :
    interpret R (meshJoin f is) ≤ z ↔ ∀ i ∈ is, interpret R (f i) ≤ z := by
  induction is with
  | nil => simp [meshJoin,botTerm]
  | cons i is ih => simp [meshJoin,joinTerm,sup_le_iff,ih]

variable (X Y Z : ℚ → Term Λ 1)

theorem gridLe (m : ℕ) (t : (Term.universal R).seqTable.family 1) :
    interpret R (grid X Y Z m) ≤ t ↔
      ∀ i ∈ meshIndices m, ∀ j ∈ meshIndices m, ∀ k ∈ meshIndices m,
      0 ≤ (i:ℚ)/m + (j:ℚ)/m + (k:ℚ)/m →
      interpret R (X ((i:ℚ)/m)) ⊓ (interpret R (Y ((j:ℚ)/m)) ⊓
        interpret R (Z ((k:ℚ)/m))) ≤ t := by
  simp only [grid,leJoin]
  refine forall_congr' fun i => imp_congr_right fun _ =>
    forall_congr' fun j => imp_congr_right fun _ =>
    forall_congr' fun k => imp_congr_right fun _ => ?_
  split
  · rename_i h
    simp [h,meetTerm]
  · rename_i h
    simp [h,botTerm]

theorem factorialMono :
    Monotone (fun u : ℕ => interpret R (grid X Y Z u.factorial)) := by
  intro m n h
  apply (gridLe R X Y Z m.factorial _).mpr
  intro i hi j hj k hk a
  have step {v : ℤ} (hv : v ∈ meshIndices m.factorial) :=
    liftIndex (Nat.factorial_pos n) (Nat.factorial_dvd_factorial h) hv
  obtain ⟨i',hi',ei⟩ := step hi
  obtain ⟨j',hj',ej⟩ := step hj
  obtain ⟨k',hk',ek⟩ := step hk
  have inc := (gridLe R X Y Z n.factorial _).mp le_rfl i' hi' j' hj' k' hk'
  rw [ei,ej,ek] at inc
  exact inc a

/-- The rational upper-rectangle supremum. -/
def median : (Term.universal R).seqTable.family 1 :=
  ⨆ p : ℚ, ⨆ q : ℚ, ⨆ r : ℚ, ⨆ _ : 0 ≤ p + q + r,
    interpret R (X p) ⊓ (interpret R (Y q) ⊓ interpret R (Z r))

theorem factorialSup :
    (⨆ u : ℕ, interpret R (grid X Y Z u.factorial)) = median R X Y Z := by
  apply le_antisymm
  · refine iSup_le fun u => (gridLe R X Y Z _ _).mpr fun i _ j _ k _ a => ?_
    exact le_iSup_of_le ((i:ℚ)/u.factorial) (le_iSup_of_le ((j:ℚ)/u.factorial)
      (le_iSup_of_le ((k:ℚ)/u.factorial) (le_iSup_of_le a le_rfl)))
  · refine iSup_le fun p => iSup_le fun q => iSup_le fun r => iSup_le fun a => ?_
    obtain ⟨u,⟨i,hi,ei⟩,⟨j,hj,ej⟩,k,hk,ek⟩ :=
      ((capture p).and ((capture q).and (capture r))).exists
    refine le_iSup_of_le u ?_
    have inc := (gridLe R X Y Z u.factorial _).mp le_rfl i hi j hj k hk
    rw [ei,ej,ek] at inc
    exact inc a

private lemma meetLimit {L : Type*} [CompleteLattice L] {r : L → ℝ}
    (strict : StrictMono r) (up : RankDirected.Ascending r)
    (modu : ∀ a b, r (a ⊔ b) + r (a ⊓ b) = r a + r b)
    {f g : ℕ → L} (hf : Monotone f) (hg : Monotone g) :
    Tendsto (fun n => r (f n ⊓ g n)) atTop (𝓝 (r ((⨆ n, f n) ⊓ ⨆ n, g n))) := by
  have sup : (⨆ n, f n ⊔ g n) = (⨆ n, f n) ⊔ ⨆ n, g n := by
    exact le_antisymm (iSup_le fun n => sup_le_sup (le_iSup f n) (le_iSup g n))
      (sup_le (iSup_le fun n => le_iSup_of_le n le_sup_left)
        (iSup_le fun n => le_iSup_of_le n le_sup_right))
  have b : Monotone (fun n => f n ⊔ g n) :=
    fun _ _ h => sup_le_sup (hf h) (hg h)
  have lim := ((RankDirected.tendsto_iSup strict up hf).add
    (RankDirected.tendsto_iSup strict up hg)).sub (RankDirected.tendsto_iSup strict up b)
  have eq (a b : L) : r (a ⊓ b) = r a + r b - r (a ⊔ b) := by linarith [modu a b]
  simp only [eq]
  rw [sup] at lim
  exact lim

/-- An exact median intersection for either sign, in the realized family.
The two triples need not be independent of one another. -/
theorem half (X' Y' Z' : ℚ → Term Λ 1)
    (h : ∀ m : ℕ, 0 < m →
      |R.r (.meet (grid X Y Z m) (grid X' Y' Z' m)) - 1/2| ≤
        6/(m:ℝ)^2 + 6/(m:ℝ)) :
    (Term.universal R).seqTable.size (median R X Y Z ⊓ median R X' Y' Z') = 1/2 := by
  have s := tendsto_const_div_atTop_nhds_zero_nat (6:ℝ)
  have small : Tendsto (fun m : ℕ => 6/(m:ℝ)^2 + 6/(m:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero,div_mul_div_comm,mul_one,pow_two] using
      ((s.mul (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))).add s)
  have lim : Tendsto (fun m => R.r (.meet (grid X Y Z m) (grid X' Y' Z' m)))
      atTop (𝓝 (1/2)) := by
    refine Metric.tendsto_nhds.mpr fun ε pos => ?_
    filter_upwards [eventually_gt_atTop 0,small.eventually (gt_mem_nhds pos)] with m hm he
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (h m hm) he
  have out := meetLimit (Term.universal R).seqTable.sizeStrict (Term.universal R).ascending
    (Term.universal R).seqTable.sizeMod (factorialMono R X Y Z) (factorialMono R X' Y' Z')
  rw [factorialSup,factorialSup] at out
  simp_rw [← meetTerm, rankInterpret] at out
  exact tendsto_nhds_unique out (lim.comp factorial_tendsto_atTop)

#print axioms factorialMono
#print axioms factorialSup
#print axioms half
end
end Graviterra.GateLimit
