import TetraStereo.Combinatorics.GridMetricSwap

/-! # The replicated median fixes the full signed three-bit flag

Two copies suffice. The finite copied cells fit the closed sum with
thresholds multiplied by √2. Regrouping is orthogonal in the base
chart and transported on the moved chart. Full recovery then uses
a rectangle and a union on the two disjoint blocks.
-/
namespace Graviterra.GridMetric
open Filter Topology MeasureTheory Set Replication RankForcing RankForcing.Table
  SignedOrbit SignedSelection
open scoped NNReal
noncomputable section

variable {S : Rules} (h : Output S) {g : Perm} (s : Bool)
local notation "P" => twin.place.plan

def copied (n : ℕ) (g : Perm) (i : ℕ) (s : Bool) (p : ℚ) :=
  CopyGrid.replace P n (cut g i s p)

theorem copiedLe (n : ℕ) (g : Perm) (i : ℕ) (p : ℚ) :
    interpret S (copied n g i s p) ≤ (linked h s g i).cut (Real.sqrt 2 * p) := by
  let l := rename g (mark i s 0)
  have e : copied n g i s p = CopyGrid.cells P n (relevel l p) := rfl
  rw [e,twin.cell,← interpretRationalMesh S _ _ _ _ (wire h g i s).cut
    (wire h (exchange 3*g) i s).cut (fun q => primitiveCut h l q) (fun q => ?_)]
  · exact gridCut_le _ _ _ _
  · change _ = interpret S (axis (rename (exchange 3) (rename g (mark i s 0))) q)
    rw [← Equiv.Perm.mul_apply, ← rename_mul]
    exact primitiveCut _ _ _

lemma replaceMesh (n : ℕ) (f : ℤ → Term Label 1) (is : List ℤ) :
    CopyGrid.replace P n (meshJoin f is) =
      meshJoin (fun i => CopyGrid.replace P n (f i)) is := by
  induction is with
  | nil => rfl
  | cons i is ih => rw [meshJoin,meshJoin,CopyGrid.replace,ih]

lemma replaceGate (n m : ℕ) (g : Perm) :
    CopyGrid.replace P n (gateGrid s g m) = GateLimit.grid
      (copied n g 0 s) (copied n g 1 s) (copied n g 2 s) m := by
  unfold gateGrid GateLimit.grid
  simp only [replaceMesh]
  congr 1
  funext i
  congr 1
  funext j
  congr 1
  funext k
  dsimp only
  split <;> rfl

theorem copiedGate (hg : Within source g.val) (n m : ℕ) :
    interpret S (CopyGrid.replace P n (gateGrid s g m)) ≤ (rowTotal h s g).cut 0 := by
  rw [replaceGate,regroup h hg s,GateLimit.gridLe]
  intro i _ j _ k _ e
  let p : ℚ := i/m
  let q : ℚ := j/m
  let r : ℚ := k/m
  have a := copiedLe h s n g 0 p
  have b := copiedLe h s n g 1 q
  have c := copiedLe h s n g 2 r
  refine (inf_le_inf a ((inf_le_inf b c).trans
    (le_plus (a := Real.sqrt 2*q + Real.sqrt 2*r) le_rfl))).trans (le_plus ?_)
  rw [← mul_add, ← mul_add, ← add_assoc]
  exact mul_nonneg (Real.sqrt_nonneg _) (by exact_mod_cast (show 0 ≤ p+q+r from e))


lemma meshLocal (f : ℤ → Term Label 1) (is : List ℤ)
    (a : ∀ i, twin.place.applies (f i)) :
    twin.place.applies (meshJoin f is) := by
  induction is with
  | nil => trivial
  | cons i is ih => exact ⟨a i,ih⟩

lemma gateLocal (hg : Within source g.val) (m : ℕ) :
    twin.place.applies (gateGrid s g m) := by
  unfold gateGrid GateLimit.grid
  apply meshLocal
  intro i
  apply meshLocal
  intro j
  apply meshLocal
  intro k
  dsimp only
  split
  · exact ⟨rename_supported hg (mark_supported (by decide : 0 ∈ source) _ _),
      rename_supported hg (mark_supported (by decide : 1 ∈ source) _ _),
      rename_supported hg (mark_supported (by decide : 2 ∈ source) _ _)⟩
  · trivial

theorem commonBound (m : ℕ) :
    S.r (intersection s m) ≤ (termRank S).r ((rowTotal h s 1).cut 0 ⊓
      (rowTotal h s gate).cut 0) := by
  have first : Within source (1 : Perm).val := Within.one _
  have active : twin.place.applies (intersection s m) :=
    ⟨gateLocal s first m,gateLocal s gate_within m⟩
  rw [← h.replicate twin.place _ active]
  apply le_of_tendsto' ((Term.universal S).limR_spec (CopyGrid.substitute P S (intersection s m)))
  intro n
  rw [CopyGrid.stage]
  change S.r (.meet (CopyGrid.replace P n.factorial (gateGrid s 1 m))
    (CopyGrid.replace P n.factorial (gateGrid s gate m))) ≤ _
  rw [← termSize,← asInf]
  exact (termRank S).mono (inf_le_inf (copiedGate h s first _ _) (copiedGate h s gate_within _ _))


theorem normal_total (g : Perm) : Normal (total h s g) 3 := by
  intro a
  rw [← total_transport h s g]
  exact (RankAction.size (R := S) ⟨rename g,h.action g⟩ _).trans (normal_three h s a)

theorem onSource (hg : Within source g.val) : Based source (total h s g) := by
  have f (i : ℕ) (hi : i ∈ source) : Based source (wire h g i s) :=
    basedPrimitive h (rename_supported hg (mark_supported hi _ _))
  exact (f 0 (by decide)).plus ((f 1 (by decide)).plus (f 2 (by decide)))

theorem onTarget (hg : Within source g.val) : Based target (total h s (exchange 3*g)) := by
  have f (i : ℕ) (hi : i ∈ source) : Based target (wire h (exchange 3*g) i s) := by
    unfold wire
    rw [rename_mul,Equiv.Perm.mul_apply]
    exact basedPrimitive h (exchange_supported 3 _ (rename_supported hg (mark_supported hi _ _)))
  exact (f 0 (by decide)).plus ((f 1 (by decide)).plus (f 2 (by decide)))

theorem rowMedian (hg : Within source g.val) :
    (termRank S).r ((rowTotal h s g).cut 0) = 1/2 :=
  (normal_sum h apart (onSource h s hg) (onTarget h s hg)
    (normal_total h s _) (normal_total h s _) 0).trans (normal_median (by norm_num))

theorem replicatedGate :
    (rowTotal h s 1).cut 0 = (rowTotal h s gate).cut 0 := by
  let U := (rowTotal h s 1).cut 0
  let V := (rowTotal h s gate).cut 0
  have c : 1/2 ≤ (termRank S).r (U ⊓ V) := by
    let D (g : Perm) (k : ℕ) := interpret S (gateGrid s g k.factorial)
    have cover (g : Perm) : (⨆ k, D g k) = median S s g :=
      GateLimit.factorialSup S _ _ _
    have limit (g : Perm) : Tendsto (fun k => (termRank S).r (D g k)) atTop
        (𝓝 ((termRank S).r (median S s g))) := by
      rw [← cover]
      exact RankDirected.tendsto_iSup (realized S).strict (Term.universal S).ascending
        (GateLimit.factorialMono S _ _ _)
    have below (g : Perm) (k : ℕ) : D g k ≤ median S s g :=
      (le_iSup (D g) k).trans (cover g).le
    have e := (termRank S).add (median S s 1) (median S s gate)
    have both : (termRank S).r (median S s 1 ⊓ median S s gate) = 1/2 := h.both s
    rw [both] at e
    apply le_of_add_le_add_left (a := (termRank S).r (median S s 1 ⊔ median S s gate))
    rw [e]
    apply le_of_tendsto' ((limit 1).add (limit gate))
    intro k
    rw [← (termRank S).add (D 1 k) (D gate k)]
    refine add_le_add ((termRank S).mono (sup_le_sup (below 1 k) (below gate k))) ?_
    have b := commonBound h s k.factorial
    rw [← termSize,intersection,← asInf] at b
    exact b
  have force (W) (le : U ⊓ V ≤ W) (a : (termRank S).r W = 1/2) : U ⊓ V = W := by
    by_contra ne
    exact ((realized S).strict (lt_of_le_of_ne le ne)).not_ge (a.le.trans c)
  exact (force U inf_le_left (rowMedian h s (g := 1) (Within.one _))).symm.trans
    (force V inf_le_right (rowMedian h s gate_within))

theorem gate_full :
    total h s 1 = total h s gate :=
  medianRecovery h apart (onSource h s (g := 1) (Within.one _))
    (onTarget h s (g := 1) (Within.one _)) (onSource h s gate_within) (onTarget h s gate_within)
    (by norm_num : (3 : ℝ≥0) ≠ 0) (normal_total h s _) (normal_total h s _)
    (replicatedGate h s)

theorem selected_gate (f : feasible) :
    ∃ S : Rules, ∃ h : Output S, Pairs S ∧ ∀ s, total h s 1 = total h s gate := by
  obtain ⟨S,i,H⟩ := exactTable.mp f
  exact ⟨S,output i H,allPairs (output i H) H,fun s => gate_full (output i H) s⟩

#print axioms copiedGate
#print axioms commonBound
#print axioms replicatedGate
#print axioms gate_full
#print axioms selected_gate

end
end Graviterra.GridMetric
