import TetraStereo.Combinatorics.RankGeometry
import TetraStereo.Combinatorics.ReplicationFinite

/-! The two-copy mesh is an ordinary finite term. The two joins run over
explicit integer lists. At the thresholds sqrt(2) * p used by replication,
the inclusion test can itself be carried out with rational arithmetic. -/
namespace Graviterra.RankForcing.Table
variable {Λ : Type} (R : Term.Rules Λ Term.Valid)

private theorem meshBot : interpret R (.zero 1) = ⊥ :=
  Subtype.ext ((Term.universal R).seqTable.representation.bot 1)

private theorem meshSup (x y : Term Λ 1) :
    interpret R (.join x y) = interpret R x ⊔ interpret R y :=
  Subtype.ext ((Term.universal R).seqTable.representation.sup
    ((Term.universal R).const x) ((Term.universal R).const y))

private theorem meshInf (x y : Term Λ 1) :
    interpret R (.meet x y) = interpret R x ⊓ interpret R y :=
  Subtype.ext ((Term.universal R).seqTable.representation.inf
    ((Term.universal R).const x) ((Term.universal R).const y))

def meshIndices (m : ℕ) : List ℤ :=
  (List.range (2*m^2+1)).map fun k : ℕ => (k:ℤ) - (m:ℤ)^2

theorem memMeshIndices (m : ℕ) (i : ℤ) :
    i ∈ meshIndices m ↔ i ∈ Finset.Icc (-((m:ℤ)^2)) ((m:ℤ)^2) := by
  rw [meshIndices,List.mem_map,Finset.mem_Icc]
  constructor
  · rintro ⟨k,h,rfl⟩
    have le := Int.ofNat_lt.mpr (List.mem_range.mp h)
    push_cast at le
    omega
  · rintro ⟨a,b⟩
    refine ⟨(i+(m:ℤ)^2).toNat,List.mem_range.mpr ?_,by omega⟩
    apply Int.ofNat_lt.mp
    push_cast
    omega

def meshJoin (f : ℤ → Term Λ 1) : List ℤ → Term Λ 1
  | [] => .zero 1
  | i::is => .join (f i) (meshJoin f is)

private theorem meshJoinLe (f : ℤ → Term Λ 1) (is : List ℤ)
    (z : (Term.universal R).seqTable.family 1) :
    interpret R (meshJoin f is) ≤ z ↔ ∀ i ∈ is, interpret R (f i) ≤ z := by
  induction is with
  | nil => simp [meshJoin,meshBot]
  | cons i is ih => simp [meshJoin,meshSup,sup_le_iff,ih]

/-- The mesh compiler takes a Boolean threshold test on rational sums. -/
def compileMesh (X Y : ℚ → Term Λ 1) (m : ℕ) (pass : ℚ → Bool) : Term Λ 1 :=
  meshJoin (fun i => meshJoin (fun j =>
    let p := (i:ℚ)/m
    let q := (j:ℚ)/m
    if pass (p+q) then .meet (X p) (Y q) else .zero 1) (meshIndices m)) (meshIndices m)

/-- Any real threshold defines a finite term. Use rationalMesh below to
compute it at the particular algebraic thresholds in the mesh tests. -/
noncomputable def termMesh (X Y : ℚ → Term Λ 1) (m : ℕ) (a : ℝ) : Term Λ 1 :=
  compileMesh X Y m (fun s => decide (a ≤ (s:ℝ)))

theorem interpretMesh (X Y : ℚ → Term Λ 1) (m : ℕ) (a : ℝ)
    (F G : ℝ → (Term.universal R).seqTable.family 1)
    (hf : ∀ p : ℚ, F p = interpret R (X p))
    (hg : ∀ p : ℚ, G p = interpret R (Y p)) :
    Replication.gridCut F G m a = interpret R (termMesh X Y m a) := by
  have cell (i j : ℤ) :
      F ((i:ℝ)/m) ⊓ G ((j:ℝ)/m) =
      interpret R (.meet (X ((i:ℚ)/m)) (Y ((j:ℚ)/m))) := by
    rw [meshInf,← hf,← hg]
    push_cast
    rfl
  have le (z : (Term.universal R).seqTable.family 1) :
      interpret R (termMesh X Y m a) ≤ z ↔ Replication.gridCut F G m a ≤ z := by
    simp only [termMesh,compileMesh,meshJoinLe,memMeshIndices,Replication.gridCut,
      iSup_le_iff,decide_eq_true_eq,Rat.cast_add,Rat.cast_div,Rat.cast_intCast,
      Rat.cast_natCast,cell]
    refine forall_congr' fun i => imp_congr_right fun _ =>
      forall_congr' fun j => imp_congr_right fun _ => ?_
    split
    · rename_i h
      simp only [h,forall_true_left]
    · rename_i h
      simp [h,meshBot]
  exact le_antisymm ((le _).mp le_rfl) ((le _).mpr le_rfl)

/-- Exact comparison with sqrt(2) times a rational. Distinguishing
the signs before squaring also handles negative thresholds. -/
def sqrtGate (p s : ℚ) : Bool :=
  if 0 ≤ p then decide (0 ≤ s ∧ 2*p^2 ≤ s^2)
  else decide (0 ≤ s ∨ s^2 ≤ 2*p^2)

theorem sqrtGate_iff (p s : ℚ) :
    sqrtGate p s = true ↔ Real.sqrt 2 * p ≤ (s:ℝ) := by
  have sq : (Real.sqrt 2 * (p:ℝ))^2 = 2*(p:ℝ)^2 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
  by_cases hp : 0 ≤ p
  · rw [sqrtGate,if_pos hp,decide_eq_true_eq]
    have ph : 0 ≤ Real.sqrt 2 * (p:ℝ) := mul_nonneg (Real.sqrt_nonneg _) (by exact_mod_cast hp)
    by_cases hs : 0 ≤ s
    · rw [and_iff_right hs,← sq_le_sq₀ ph (by exact_mod_cast hs : 0 ≤ (s:ℝ)),sq]
      norm_cast
    · have e : (s:ℝ) < 0 := by exact_mod_cast lt_of_not_ge hs
      simp [hs,not_le.mpr (e.trans_le ph)]
  · rw [sqrtGate,if_neg hp,decide_eq_true_eq]
    have ph : Real.sqrt 2 * (p:ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (by exact_mod_cast (lt_of_not_ge hp).le)
    by_cases hs : 0 ≤ s
    · exact iff_of_true (.inl hs) (ph.trans (by exact_mod_cast hs))
    · have e : (s:ℝ) < 0 := by exact_mod_cast lt_of_not_ge hs
      have g := sq_le_sq₀ (neg_nonneg.mpr e.le) (neg_nonneg.mpr ph)
      rw [neg_sq,neg_sq,neg_le_neg_iff,sq] at g
      rw [or_iff_right hs,← g]
      norm_cast

def rationalMesh (X Y : ℚ → Term Λ 1) (m : ℕ) (p : ℚ) : Term Λ 1 :=
  compileMesh X Y m (sqrtGate p)

theorem rationalMesh_eq (X Y : ℚ → Term Λ 1) (m : ℕ) (p : ℚ) :
    rationalMesh X Y m p = termMesh X Y m (Real.sqrt 2 * p) := by
  apply congrArg (compileMesh X Y m)
  funext s
  apply Bool.eq_iff_iff.mpr
  rw [sqrtGate_iff,decide_eq_true_eq]

theorem interpretRationalMesh (X Y : ℚ → Term Λ 1) (m : ℕ) (p : ℚ)
    (F G : ℝ → (Term.universal R).seqTable.family 1)
    (hf : ∀ t : ℚ, F t = interpret R (X t))
    (hg : ∀ t : ℚ, G t = interpret R (Y t)) :
    Replication.gridCut F G m (Real.sqrt 2 * p) = interpret R (rationalMesh X Y m p) := by
  rw [rationalMesh_eq]
  exact interpretMesh R X Y _ _ _ _ hf hg

#print axioms memMeshIndices
#print axioms interpretMesh
#print axioms sqrtGate_iff
#print axioms rationalMesh_eq
#print axioms interpretRationalMesh
end Graviterra.RankForcing.Table
