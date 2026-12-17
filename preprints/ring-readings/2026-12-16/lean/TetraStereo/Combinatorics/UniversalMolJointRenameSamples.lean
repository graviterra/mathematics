import TetraStereo.Combinatorics.UniversalMolJointRenameSignal

/-!
# How often can two different poses have the same minimum reading?

Each relabelling produces one polynomial. At a collision, two of
these polynomials meet, even when the minimizing permutations change
with the base. Distinct orbits have disjoint polynomial sets. Thus
only finitely many bases can collide, with a bound depending on the
numbers of distinct polynomials rather than their multiplicities.

The input poses here are arbitrary real tuples. No finiteness or
algebraicity assumption is made on the space of allowed poses.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename.Sweep
open HexagonStrip Polynomial

noncomputable section

variable {J : Type}

theorem word_eval (t : ℝ) (v : J → ℝ) (js : List J) :
    (word v js).eval t = read t v js := by
  induction js with
  | nil => simp [word,read]
  | cons j js ih => simp [word,read,ih]

theorem word_degree (v : J → ℝ) (js : List J) :
    (word v js).natDegree ≤ js.length - 1 := by
  induction js with
  | nil => simp [word]
  | cons j js ih =>
    rw [word,List.length_cons,Nat.add_sub_cancel]
    apply natDegree_add_le_of_degree_le (by simp)
    cases js with
    | nil => simp [word]
    | cons k ks =>
      apply natDegree_mul_le.trans
      rw [natDegree_X]
      simp only [List.length_cons,Nat.add_sub_cancel] at ih ⊢
      omega

variable {n : ℕ} (G : Scheme n) (p q : Fin n → V)

def branches (p : Fin n → V) : Finset ℝ[X] :=
  G.moves.toFinset.image fun g => word (values (p ∘ g)) (labels n)

def intersections (a b : ℝ[X]) := (a - b).roots.toFinset

def exceptional :=
  (branches G p).biUnion fun a => (branches G q).biUnion (intersections a)

def budget := G.moves.toFinset.card ^ 2 * ((labels n).length - 1)

theorem branch_degree {a : ℝ[X]} (h : a ∈ branches G p) :
    a.natDegree ≤ (labels n).length - 1 := by
  obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp h
  exact word_degree _ _

theorem disjoint (h : ¬ Related G p q) : Disjoint (branches G p) (branches G q) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨k,hk,eq⟩ := Finset.mem_image.mp hb
  have e := funext fun j => word_injective _ eq.symm j (labels_full n j)
  exact h ((shifted G p (List.mem_toFinset.mp hg)).symm.trans
    ((of_proper G ((values_iff _ _).mp e)).trans (shifted G q (List.mem_toFinset.mp hk))))

theorem active (t : ℝ) : ∃ a ∈ branches G p, a.eval t = signal G t p := by
  obtain ⟨g,hg,e⟩ := attained G t p
  exact ⟨_,Finset.mem_image.mpr ⟨g,List.mem_toFinset.mpr hg,rfl⟩,
    (word_eval t _ _).trans e.symm⟩

theorem collision (h : ¬ Related G p q) {t : ℝ}
    (e : signal G t p = signal G t q) : t ∈ exceptional G p q := by
  obtain ⟨a,ha,ea⟩ := active G p t
  obtain ⟨b,hb,eb⟩ := active G q t
  have ne : a ≠ b := by
    rintro rfl
    exact Finset.disjoint_left.mp (disjoint G p q h) ha hb
  exact Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_biUnion.mpr ⟨b,hb,
    Multiset.mem_toFinset.mpr ((mem_roots (sub_ne_zero.mpr ne)).mpr
      (by rw [IsRoot.def,eval_sub,ea,eb,e,sub_self]))⟩⟩

theorem exceptional_adaptive : (exceptional G p q).card ≤
    (branches G p).card * (branches G q).card * ((labels n).length - 1) := by
  rw [mul_assoc]
  apply Finset.card_biUnion_le_card_mul
  intro a ha
  apply Finset.card_biUnion_le_card_mul
  intro b hb
  exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
    ((natDegree_sub_le _ _).trans (max_le (branch_degree G p ha) (branch_degree G q hb))))

theorem exceptional_bound : (exceptional G p q).card ≤ budget G := by
  apply (exceptional_adaptive G p q).trans
  rw [budget,sq]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul Finset.card_image_le Finset.card_image_le)

theorem collisions_bound (h : ¬ Related G p q) :
    {t | signal G t p = signal G t q}.Finite ∧
    {t | signal G t p = signal G t q}.ncard ≤ budget G := by
  have sub : {t | signal G t p = signal G t q} ⊆ (exceptional G p q : Set ℝ) :=
    fun _ e => collision G p q h e
  have fin := (exceptional G p q).finite_toSet
  refine ⟨fin.subset sub,(Set.ncard_le_ncard sub fin).trans ?_⟩
  rw [Set.ncard_coe_finset]
  exact exceptional_bound G p q

end

assert_kernel_only word_eval
assert_kernel_only word_degree
assert_kernel_only branch_degree
assert_kernel_only disjoint
assert_kernel_only active
assert_kernel_only collision
assert_kernel_only exceptional_adaptive
assert_kernel_only exceptional_bound
assert_kernel_only collisions_bound

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename.Sweep
