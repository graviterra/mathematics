import TetraStereo.Combinatorics.ShortKernelLocal
import TetraStereo.Combinatorics.ShortKernelTree

/-!
# Gluing local four-row spaces along overlapping nine-point patches

An equation on one patch is extended by zero outside the patch. The
kernel of the combined equations consists of exactly the functions
affine on every patch. If these functions are globally affine, the
kernel has dimension at most six. The large prime ensures the constant
row equations vanish already over the integers.
-/

namespace Zakharov.Last
open ShortDimension Finset

variable {P : Type} {p : ℕ} [Fact p.Prime]

def Local (f : P → Fin 9 ↪ Fin 48) (W : P → Fin 9 → Fin 3 → ZMod p)
    (v : Fin 48 → ZMod p) : Prop :=
  ∀ a : P, v ∘ f a ∈ LinearMap.range (ev (W a))

private theorem extend_eval (g : Fin 9 ↪ Fin 48) (r : Fin 9 → ℤ) (v : Fin 48 → ZMod p) :
    ∑ j, ((Function.extend g r 0 j : ℤ) : ZMod p) * v j =
      ∑ j, (r j : ZMod p) * v (g j) := by
  rw [← sum_subset (subset_univ (univ.image g))
    (f := fun j => ((Function.extend g r 0 j : ℤ) : ZMod p) * v j) (fun j _ hj => ?_),
    sum_image g.injective.injOn]
  · simp only [g.injective.extend_apply]
  · simp only [Function.extend_apply' (f := g) r (0 : Fin 48 → ℤ) j (by simpa using hj),
      Pi.zero_apply, Int.cast_zero, zero_mul]

private theorem exact_zero (hp : 2^1048576 < p) (r : Fin 48 → ℤ)
    (hr : ∀ j, (r j).natAbs ≤ 2^2685) (hz : ∑ j, (r j : ZMod p) = 0) :
    ∑ j, r j = 0 := by
  have bd (s : Finset (Fin 48)) : (∑ j ∈ s, r j).natAbs ≤ s.card * 2^2685 := by
    induction s using Finset.induction_on with
    | empty => rw [sum_empty, card_empty, zero_mul, Int.natAbs_zero]
    | @insert i s hi ih =>
      rw [sum_insert hi,card_insert_of_notMem hi,add_mul,one_mul,add_comm (s.card * _)]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hr i) ih)
  have b := bd univ
  rw [card_univ,Fintype.card_fin] at b
  have lt := (b.trans (by decide +kernel : 48 * (2:ℕ)^2685 ≤ 2^2691)).trans_lt
    ((power (by decide : 2691 ≤ 1048576)).trans_lt hp)
  rw [← Int.cast_sum] at hz
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((CharP.intCast_eq_zero_iff (ZMod p) p _).mp hz) (by simpa using lt)

theorem glue_local [Fintype P] (hp : 2^1048576 < p)
    (f : P → Fin 9 ↪ Fin 48) (W : P → Fin 9 → Fin 3 → ZMod p)
    (X : Fin 48 → Fin 5 → ZMod p)
    (hx : ∀ j, Local f W (fun i => X i j))
    (hg : ∀ v, Local f W v → v ∈ LinearMap.range (ev X))
    (hb : ∀ a, ∃ B : Matrix (Fin 4) (Fin 9) ℤ, (∀ i j, (B i j).natAbs ≤ 2^297) ∧
      LinearIndependent (ZMod p) (B.map (Int.castRingHom (ZMod p))).row ∧
      Submodule.span (ZMod p) (Set.range (B.map (Int.castRingHom (ZMod p))).row) =
        LinearMap.range (ev (W a))) :
    ∃ A : Matrix (P × Fin 9) (Fin 48) ℤ, Equations X A := by
  classical
  choose B smallB ind span using hb
  choose D smallD localD using fun a => local_rows (B a) (smallB a) (ind a)
  let A : Matrix (P × Fin 9) (Fin 48) ℤ :=
    Matrix.of fun i => Function.extend (f i.1) ((D i.1) i.2) 0
  have bound (i) (j) : (A i j).natAbs ≤ 2^2685 := by
    change (Function.extend (f i.1) ((D i.1) i.2) 0 j).natAbs ≤ _
    by_cases h : ∃ k, f i.1 k = j
    · obtain ⟨k,rfl⟩ := h
      rw [(f i.1).injective.extend_apply]
      exact smallD _ _ _
    · rw [Function.extend_apply' (f := f i.1) _ _ j h, Pi.zero_apply, Int.natAbs_zero]
      exact Nat.zero_le _
  have eq (v : Fin 48 → ZMod p) :
      (∀ i, ∑ j, (A i j : ZMod p) * v j = 0) ↔ Local f W v := by
    rw [Prod.forall]
    apply forall_congr'
    intro a
    rw [← span a, ← localD]
    exact forall_congr' fun i => iff_of_eq
      (congrArg (· = 0) (extend_eval (f a) (D a i) v))
  refine ⟨A,bound,?_,fun i l => (eq _).mpr (hx l) i,?_⟩
  · intro i
    have h1 : Local f W (fun _ => 1) := by
      intro a
      refine ⟨(1,0),?_⟩
      funext j
      simp [ev]
    apply exact_zero hp (A i) (bound i)
    simpa only [mul_one] using (eq _).mpr h1 i
  · let M := A.map (Int.castRingHom (ZMod p))
    have le : LinearMap.ker M.mulVecLin ≤ LinearMap.range (ev X) := by
      intro v hv
      exact hg v ((eq v).mp fun i => congrFun (LinearMap.mem_ker.mp hv) i)
    have h := M.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card] at h
    exact h.symm.le.trans (Nat.add_le_add_left
      ((Submodule.finrank_mono le).trans (dim_le X)) _)

assert_kernel_only glue_local
#print axioms Zakharov.Last.glue_local
end Zakharov.Last
