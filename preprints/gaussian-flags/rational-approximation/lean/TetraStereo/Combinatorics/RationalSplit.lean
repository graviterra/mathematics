import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.Linarith

/-!
# Exact matrix independence from a finite chain

For a finite arrangement A of rational subspaces, exact independent ranks
against a spectator B imply a retraction onto B preserving every member
of A. In particular the same complement splits all those subspaces.
The converse uses one chain of stable subspaces and a compatible projection.
The last section specializes the column pivots of SevenModel to finite rank.
-/
namespace Graviterra.RationalSplit

noncomputable section
open Module

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  [FiniteDimensional ℚ V] [FiniteDimensional ℚ W]

omit [FiniteDimensional ℚ W] in
theorem image_rank (L : V →ₗ[ℚ] W) (P : Submodule ℚ V) :
    finrank ℚ (P.map L) + finrank ℚ ↥(P ⊓ LinearMap.ker L) = finrank ℚ P := by
  have h := LinearMap.finrank_range_add_finrank_ker (L.domRestrict P)
  have e := (P.equivSubtypeMap ((LinearMap.ker L).comap P.subtype)).finrank_eq
  rw [Submodule.map_comap_subtype] at e
  rwa [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, e] at h

theorem balance (L : V →ₗ[ℚ] W) (P : Submodule ℚ V) (D : Submodule ℚ W) :
    finrank ℚ ↥(P.map L ⊔ D) + finrank ℚ ↥(P ⊓ D.comap L) =
      finrank ℚ P + finrank ℚ D := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (P.map L) D
  have h₁ := image_rank L P
  have h₂ := image_rank L (P ⊓ D.comap L)
  have hk : LinearMap.ker L ≤ D.comap L := by
    intro x hx
    change L x ∈ D
    rw [LinearMap.mem_ker.mp hx]
    exact D.zero_mem
  rw [inf_assoc, inf_eq_right.mpr hk] at h₂
  rw [Submodule.map_inf_eq_map_inf_comap] at h
  omega

variable {r t ι : Type}

def box (D : r → Submodule ℚ V) : Submodule ℚ (r → V) where
  carrier := {x | ∀ i, x i ∈ D i}
  zero_mem' i := (D i).zero_mem
  add_mem' hx hy i := (D i).add_mem (hx i) (hy i)
  smul_mem' c _ hx i := (D i).smul_mem c (hx i)

def copies (B : Submodule ℚ V) (r : Type) := box (fun _ : r => B)

def matrix [Fintype t] (M : r → t → ℚ) : (t → V) →ₗ[ℚ] (r → V) where
  toFun x i := ∑ j, M i j • x j
  map_add' x y := by ext; simp [smul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    ext i
    simp only [Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

omit [FiniteDimensional ℚ V] in
theorem matrix_le [Fintype t] (B : Submodule ℚ V) (M : r → t → ℚ) :
    (copies B t).map (matrix M) ≤ copies B r := by
  rintro _ ⟨x, hx, rfl⟩ i
  exact B.sum_mem (fun j _ => B.smul_mem _ (hx j))

def exactRank [Fintype r] (B : Submodule ℚ V) (S : Submodule ℚ (r → V)) : Prop :=
  finrank ℚ V * finrank ℚ ↥(S ⊓ copies B r) = finrank ℚ B * finrank ℚ S

/-- Only the box of marked spaces (or zero), its preimage, its sum with
the image, and the full input space are required. -/
def Tests (A : ι → Submodule ℚ V) (B : Submodule ℚ V) : Prop :=
  ∀ {r t : Type} [Fintype r] [Fintype t] (M : r → t → ℚ) (D : r → Submodule ℚ V),
    (∀ i, D i = ⊥ ∨ ∃ j, D i = A j) →
    exactRank B (⊤ : Submodule ℚ (t → V)) ∧
    exactRank B (box D) ∧ exactRank B ((box D).comap (matrix M)) ∧
    exactRank B ((⊤ : Submodule ℚ (t → V)).map (matrix M) ⊔ box D)

theorem restrict_image [Fintype t] [Fintype r] {A : ι → Submodule ℚ V}
    {B : Submodule ℚ V} (h : Tests A B) (hn : 0 < finrank ℚ V)
    (M : r → t → ℚ) (D : r → Submodule ℚ V) (hD : ∀ i, D i = ⊥ ∨ ∃ j, D i = A j) :
    (copies B t).map (matrix M) ⊔ (box D ⊓ copies B r) =
      ((⊤ : Submodule ℚ (t → V)).map (matrix M) ⊔ box D) ⊓ copies B r := by
  obtain ⟨ht,hd,hp,hs⟩ := h M D hD
  have hl := matrix_le B M
  have hle : (copies B t).map (matrix M) ⊔ (box D ⊓ copies B r) ≤
      ((⊤ : Submodule ℚ (t → V)).map (matrix M) ⊔ box D) ⊓ copies B r :=
    le_inf (sup_le_sup (Submodule.map_mono le_top) inf_le_left) (sup_le hl inf_le_right)
  have hm : copies B t ≤ (copies B r).comap (matrix M) :=
    Submodule.map_le_iff_le_comap.mp hl
  have he := balance (matrix M) (copies B t) (box D ⊓ copies B r)
  rw [Submodule.comap_inf, ← inf_assoc, inf_eq_left.mpr (inf_le_left.trans hm),
    inf_comm (copies B t)] at he
  have he' := balance (matrix M) (⊤ : Submodule ℚ (t → V)) (box D)
  rw [top_inf_eq] at he'
  unfold exactRank at ht hd hp hs
  rw [top_inf_eq] at ht
  have h₁ := congrArg (fun n => finrank ℚ V * n) he
  have h₂ := congrArg (fun n => finrank ℚ B * n) he'
  simp only [Nat.mul_add] at h₁ h₂
  apply Submodule.eq_of_le_of_finrank_eq hle
  apply Nat.eq_of_mul_eq_mul_left hn
  omega

/-- Simultaneous interpolation modulo marked subspaces. The identity
solves the prescribed congruences in V. There is also a solution into B. -/
theorem interpolate [Fintype r] {A : ι → Submodule ℚ V} {B : Submodule ℚ V}
    (h : Tests A B) (hn : 0 < finrank ℚ V)
    (D : r → Submodule ℚ V) (hD : ∀ i, D i = ⊥ ∨ ∃ j, D i = A j)
    (x z : r → V) (hz : ∀ i, z i ∈ B) (hx : ∀ i, z i - x i ∈ D i) :
    ∃ P : V →ₗ[ℚ] B, ∀ i, z i - (P (x i) : V) ∈ D i := by
  let b := finBasis ℚ V
  let M (i : r) (j : Fin (finrank ℚ V)) := b.repr (x i) j
  have he : matrix M (⇑b) = x := funext fun i => b.sum_repr (x i)
  have hm : z ∈ ((⊤ : Submodule ℚ (Fin (finrank ℚ V) → V)).map (matrix M) ⊔ box D)
      ⊓ copies B r :=
    ⟨Submodule.mem_sup.mpr ⟨x, ⟨⇑b,Submodule.mem_top,he⟩, z-x, hx, add_sub_cancel _ _⟩, hz⟩
  rw [← restrict_image h hn M D hD] at hm
  obtain ⟨_, ⟨v, hv, rfl⟩, w, hw, hwz⟩ := Submodule.mem_sup.mp hm
  let u : Fin (finrank ℚ V) → B := fun j => ⟨v j, hv j⟩
  let P := b.constr ℚ u
  refine ⟨P, ?_⟩
  intro i
  have hi : (P (x i) : V) = matrix M v i := by
    change B.subtype (P (x i)) = _
    conv_lhs => rw [← b.sum_repr (x i)]
    simp only [P,map_sum,map_smul,Basis.constr_basis]
    rfl
  rw [hi, ← show (matrix M v i + w i) = z i from congrFun hwz i, add_sub_cancel_left]
  exact hw.1 i

def rows (A : ι → Submodule ℚ V) (B : Submodule ℚ V) :=
  (Σ j, Fin (finrank ℚ (A j))) ⊕ Fin (finrank ℚ B)

instance [Fintype ι] (A : ι → Submodule ℚ V) (B : Submodule ℚ V) : Fintype (rows A B) := by
  unfold rows
  infer_instance

theorem retraction [Fintype ι] {A : ι → Submodule ℚ V} {B : Submodule ℚ V}
    (h : Tests A B) (hn : 0 < finrank ℚ V) :
    ∃ P : V →ₗ[ℚ] B, (∀ x : B, P x = x) ∧
      ∀ j, ∀ x ∈ A j, (P x : V) ∈ A j := by
  let a (j : ι) := finBasis ℚ (A j)
  let b := finBasis ℚ B
  let D : rows A B → Submodule ℚ V := Sum.elim (fun e => A e.1) (fun _ => ⊥)
  let x : rows A B → V :=
    Sum.elim (fun e => (a e.1 e.2 : V)) (fun i => (b i : V))
  let z : rows A B → V := Sum.elim (fun _ => 0) (fun i => (b i : V))
  have hD (i : rows A B) : D i = ⊥ ∨ ∃ j, D i = A j := by
    cases i with
    | inl e => exact Or.inr ⟨e.1, rfl⟩
    | inr i => exact Or.inl rfl
  have hz (i : rows A B) : z i ∈ B := by
    cases i with
    | inl e => exact B.zero_mem
    | inr i => exact (b i).property
  have hx (i : rows A B) : z i - x i ∈ D i := by
    cases i with
    | inl e => exact (A e.1).sub_mem (A e.1).zero_mem (a e.1 e.2).property
    | inr i => simp [x,z]
  obtain ⟨P,hP⟩ := interpolate h hn D hD x z hz hx
  refine ⟨P, ?_, ?_⟩
  · have hf : P.comp B.subtype = LinearMap.id := by
      apply b.ext
      intro i
      have hi : (b i : V) - (P (b i) : V) = 0 := hP (Sum.inr i)
      exact Subtype.ext (sub_eq_zero.mp hi).symm
    exact fun u => LinearMap.congr_fun hf u
  · intro j v hv
    let F := B.subtype.comp (P.comp (A j).subtype)
    have hi (i : Fin (finrank ℚ (A j))) : F (a j i) ∈ A j := by
      have hu : 0 - F (a j i) ∈ A j := hP (Sum.inl ⟨j,i⟩)
      simpa using hu
    change F ⟨v, hv⟩ ∈ A j
    rw [← (a j).sum_repr ⟨v, hv⟩,map_sum]
    exact (A j).sum_mem (fun i _ => by rw [map_smul]; exact (A j).smul_mem _ (hi i))

/-- A single projection onto B fixes all of B and preserves the whole
arrangement, including in the zero-dimensional case. -/
theorem projection [Fintype ι] {A : ι → Submodule ℚ V} {B : Submodule ℚ V}
    (h : Tests A B) : ∃ P : V →ₗ[ℚ] B, (∀ x : B, P x = x) ∧
      ∀ j, ∀ x ∈ A j, (P x : V) ∈ A j := by
  rcases subsingleton_or_nontrivial V with hs | hn
  · exact ⟨0, fun x => Subsingleton.elim _ _, fun j _ _ => (A j).zero_mem⟩
  exact retraction h Module.finrank_pos

/-- One complement works simultaneously for every marked subspace. -/
theorem common_complement [Fintype ι] {A : ι → Submodule ℚ V} {B : Submodule ℚ V}
    (h : Tests A B) :
    ∃ C : Submodule ℚ V, IsCompl B C ∧
      ∀ j, A j = (A j ⊓ B) ⊔ (A j ⊓ C) := by
  obtain ⟨P,hP,ha⟩ := projection h
  refine ⟨LinearMap.ker P, LinearMap.isCompl_of_proj hP, ?_⟩
  intro j
  apply le_antisymm _ (sup_le inf_le_left inf_le_left)
  intro x hx
  have hk : x - (P x : V) ∈ LinearMap.ker P := by
    rw [LinearMap.mem_ker,map_sub,hP,sub_self]
  exact Submodule.mem_sup.mpr ⟨(P x : V), ⟨ha j x hx, (P x).property⟩,
    x - (P x : V), ⟨(A j).sub_mem hx (ha j x hx), hk⟩, add_sub_cancel _ _⟩

/-- Restricting the complement to any larger cut gives a simultaneous
splitting of that cut. This supports iteration on nested spectators. -/
theorem nested_step [Fintype ι] {A : ι → Submodule ℚ V} {B B' : Submodule ℚ V}
    (h : Tests A B) (hle : B ≤ B') :
    ∃ C : Submodule ℚ V, Disjoint B C ∧ B' = B ⊔ C ∧
      ∀ j, A j ⊓ B' = (A j ⊓ B) ⊔ (A j ⊓ C) := by
  obtain ⟨P,hP,ha⟩ := projection h
  refine ⟨B' ⊓ LinearMap.ker P, (LinearMap.isCompl_of_proj hP).disjoint.mono_right
    inf_le_right, ?_, ?_⟩
  · apply le_antisymm _ (sup_le hle inf_le_left)
    intro x hx
    have hk : x - (P x : V) ∈ LinearMap.ker P := by
      rw [LinearMap.mem_ker,map_sub,hP,sub_self]
    exact Submodule.mem_sup.mpr ⟨(P x : V), (P x).property,
      x - (P x : V), ⟨B'.sub_mem hx (hle (P x).property), hk⟩, add_sub_cancel _ _⟩
  · intro j
    apply le_antisymm _ (sup_le (inf_le_inf_left _ hle) (inf_le_inf_left _ inf_le_left))
    rintro x ⟨hx,hx'⟩
    have hk : x - (P x : V) ∈ LinearMap.ker P := by
      rw [LinearMap.mem_ker,map_sub,hP,sub_self]
    exact Submodule.mem_sup.mpr ⟨(P x : V), ⟨ha j x hx, (P x).property⟩,
      x - (P x : V), ⟨(A j).sub_mem hx (ha j x hx), B'.sub_mem hx' (hle (P x).property), hk⟩,
      add_sub_cancel _ _⟩

#print axioms projection
#print axioms common_complement
#print axioms nested_step


/-- Invariance under all rational endomorphisms preserving each marking. -/
def Stable (A : ι → Submodule ℚ V) (U : Submodule ℚ V) : Prop :=
  ∀ P : V →ₗ[ℚ] V, (∀ j, ∀ x ∈ A j, P x ∈ A j) → ∀ x ∈ U, P x ∈ U

private def rowEval [Fintype t] (l : t → ℚ) : (t → V) →ₗ[ℚ] V where
  toFun x := ∑ j, l j • x j
  map_add' x y := by simp [smul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

/-- Append one homogeneous equation to test the kernel of evaluation. -/
private theorem tested_image [Fintype t] [Fintype r] [Fintype ι]
    {A : ι → Submodule ℚ V} {B : Submodule ℚ V} (h : Tests A B)
    (M : r → t → ℚ) (D : r → Submodule ℚ V) (hD : ∀ i, D i = ⊥ ∨ ∃ j, D i = A j)
    (l : t → ℚ) :
    let E := (box D).comap (matrix M)
    finrank ℚ V * finrank ℚ ↥(E.map (rowEval l) ⊓ B) =
      finrank ℚ B * finrank ℚ (E.map (rowEval l)) := by
  let E := (box D).comap (matrix M)
  let L : (t → V) →ₗ[ℚ] V := rowEval l
  let D' : Option r → Submodule ℚ V := fun i => Option.elim i ⊥ D
  let M' : Option r → t → ℚ := fun i => Option.elim i l M
  have hd' (i : Option r) : D' i = ⊥ ∨ ∃ j, D' i = A j := by
    cases i with
    | none => exact Or.inl rfl
    | some j => exact hD j
  have hk : (box D').comap (matrix M') = E ⊓ LinearMap.ker L := by
    ext x
    constructor
    · intro hx
      exact ⟨fun i => hx (some i), LinearMap.mem_ker.mpr (hx none)⟩
    · rintro ⟨he,hk⟩ i
      cases i with
      | none => exact LinearMap.mem_ker.mp hk
      | some j => exact he j
  have he : exactRank B E := (h M D hD).2.2.1
  have hek : exactRank B (E ⊓ LinearMap.ker L) := hk ▸ (h M' D' hd').2.2.1
  obtain ⟨P,hP,ha⟩ := projection h
  have hm : (E ⊓ copies B t).map L = E.map L ⊓ B := by
    apply le_antisymm
    · refine le_inf (Submodule.map_mono inf_le_left) ?_
      rintro _ ⟨x, ⟨_, hx⟩, rfl⟩
      exact B.sum_mem fun i _ => B.smul_mem _ (hx i)
    · rintro _ ⟨⟨x,hx,rfl⟩, hb⟩
      let F := B.subtype.comp P
      refine ⟨fun j => F (x j), ⟨?_, fun j => (P (x j)).property⟩, ?_⟩
      · intro i
        have hi : matrix M (fun j => F (x j)) i = F (matrix M x i) := by
          change ∑ j, M i j • F (x j) = F (∑ j, M i j • x j)
          rw [map_sum]; simp only [map_smul]
        rw [hi]
        have hu : matrix M x i ∈ D i := hx i
        rcases hD i with hz | ⟨j,hj⟩
        · rw [hz] at hu ⊢
          rw [show matrix M x i = 0 from hu, map_zero]
          exact Submodule.zero_mem _
        · rw [hj] at hu ⊢
          exact ha j _ hu
      · have hf : F (L x) = L x := congrArg B.subtype (hP ⟨L x, hb⟩)
        refine Eq.trans ?_ hf
        change ∑ j, l j • F (x j) = F (∑ j, l j • x j)
        rw [map_sum]; simp only [map_smul]
  have e := image_rank L (E ⊓ copies B t)
  rw [hm, inf_right_comm E] at e
  have h₁ := congrArg (fun n => finrank ℚ V * n) e
  have h₂ := congrArg (fun n => finrank ℚ B * n) (image_rank L E)
  unfold exactRank at he hek
  simp only [Nat.mul_add] at h₁ h₂
  change finrank ℚ V * finrank ℚ ↥(E.map L ⊓ B) = finrank ℚ B * finrank ℚ (E.map L)
  omega

/-- Every stable subspace is the image of a finite matrix preimage.
Use one endomorphism for each basis vector of U and sum their respective
values there. Stability gives containment, and scalar endomorphisms
already attain all of U. -/
theorem stable_test [Fintype ι] {A : ι → Submodule ℚ V} {B U : Submodule ℚ V}
    (h : Tests A B) (hu : Stable A U) :
    finrank ℚ V * finrank ℚ ↥(U ⊓ B) = finrank ℚ B * finrank ℚ U := by
  let I := Fin (finrank ℚ U)
  let J := Fin (finrank ℚ V)
  let R := I × (Σ j, Fin (finrank ℚ (A j)))
  let u := finBasis ℚ U
  let b := finBasis ℚ V
  let a (j : ι) := finBasis ℚ (A j)
  let D (r : R) := A r.2.1
  let M (r : R) (t : I × J) : ℚ := if t.1 = r.1 then
    b.repr (a r.2.1 r.2.2 : V) t.2 else 0
  let l (t : I × J) := b.repr (u t.1 : V) t.2
  let E := (box D).comap (matrix M)
  let L : (I × J → V) →ₗ[ℚ] V := rowEval l
  let F (x : I × J → V) (i : I) := b.constr ℚ (fun j => x (i,j))
  have fe (x : I × J → V) (i : I) (v : V) :
      F x i v = ∑ j, b.repr v j • x (i,j) := by
    conv_lhs => rw [← b.sum_repr v]
    simp only [F,map_sum,map_smul,Basis.constr_basis]
  have me (x : I × J → V) (r : R) :
      matrix M x r = F x r.1 (a r.2.1 r.2.2 : V) := by
    rw [fe]
    change (∑ t : I × J, M r t • x t) = _
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single r.1]
    · simp only [M,if_true]
      rfl
    · intro i _ hi
      simp [M,hi]
    · simp
  have le (x : I × J → V) : L x = ∑ i : I, F x i (u i : V) := by
    change (∑ t : I × J, l t • x t) = _
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun i _ => (fe x i (u i : V)).symm)
  have he : E.map L = U := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rw [le]
      apply U.sum_mem
      intro i _
      apply hu (F x i) _ _ (u i).property
      intro j v hv
      let G := (F x i).comp (A j).subtype
      have hi (k : Fin (finrank ℚ (A j))) : G (a j k) ∈ A j := by
        have hz : matrix M x (i, ⟨j,k⟩) ∈ A j := hx (i, ⟨j,k⟩)
        rw [me] at hz
        exact hz
      change G ⟨v,hv⟩ ∈ A j
      rw [← (a j).sum_repr ⟨v,hv⟩,map_sum]
      exact (A j).sum_mem fun k _ => by rw [map_smul]; exact (A j).smul_mem _ (hi k)
    · intro v hv
      let y : U := ⟨v,hv⟩
      let c (i : I) := u.repr y i
      let x (t : I × J) := c t.1 • b t.2
      have hf (i : I) : F x i = c i • LinearMap.id := by
        apply b.ext
        intro j
        simp only [F,Basis.constr_basis]
        rfl
      refine ⟨x, ?_, ?_⟩
      · intro r
        change matrix M x r ∈ A r.2.1
        rw [me,hf]
        exact (A r.2.1).smul_mem _ (a r.2.1 r.2.2).property
      · rw [le]
        have hy := congrArg U.subtype (u.sum_repr y)
        simp only [map_sum,map_smul] at hy
        simp only [hf,LinearMap.smul_apply,LinearMap.id_apply]
        exact hy
  have hD (r : R) : D r = ⊥ ∨ ∃ j, D r = A j := Or.inr ⟨r.2.1, rfl⟩
  rw [← he]
  exact tested_image h M D hD l

#print axioms stable_test

/-- One-coordinate rank identities lift to an arbitrary finite direct power.
The projection P preserves the tuple space and every coordinate vanishing
condition, so the images of the restricted tuples are exact intersections. -/
theorem diagonal_rank [Fintype r] (P : V →ₗ[ℚ] V) (S : Submodule ℚ (r → V))
    (h : ∀ x ∈ S, (fun i => P (x i)) ∈ S) (B : Submodule ℚ V)
    (pfix : ∀ x ∈ B, P x = x) (prange : ∀ x, P x ∈ B) (m n : ℕ)
    (hu : ∀ (I : Finset r) (i : r) (T : Submodule ℚ (r → V)),
      (∀ x, x ∈ T ↔ x ∈ S ∧ ∀ j ∈ I, x j = 0) →
      m * finrank ℚ ↥(T.map (LinearMap.proj i) ⊓ B) =
        n * finrank ℚ (T.map (LinearMap.proj i))) :
    m * finrank ℚ ↥(S ⊓ copies B r) = n * finrank ℚ S := by
  classical
  have aux : ∀ (I : Finset r) (T : Submodule ℚ (r → V)),
      (∀ x, x ∈ T ↔ x ∈ S ∧ ∀ j ∉ I, x j = 0) →
      m * finrank ℚ ↥(T ⊓ copies B r) = n * finrank ℚ T := by
    intro I
    induction I using Finset.induction_on with
    | empty =>
      intro T ht
      have e : T = ⊥ := eq_bot_iff.mpr (by
        intro x hx
        change x = 0
        exact (funext fun j => ((ht x).mp hx).2 j (by simp)))
      rw [e,bot_inf_eq,finrank_bot,mul_zero,mul_zero]
    | @insert i I hi ih =>
      intro T ht
      let L : (r → V) →ₗ[ℚ] V := LinearMap.proj i
      have ht' : ∀ x, x ∈ T ⊓ LinearMap.ker L ↔ x ∈ S ∧ ∀ j ∉ I, x j = 0 := by
        intro x
        rw [Submodule.mem_inf,ht,LinearMap.mem_ker]
        change (_ ∧ _) ∧ x i = 0 ↔ _
        constructor
        · rintro ⟨⟨hx,hz⟩,hxi⟩
          refine ⟨hx,fun j hj => ?_⟩
          by_cases e : j = i
          · exact e.symm ▸ hxi
          · exact hz j (by simp [e,hj])
        · rintro ⟨hx,hz⟩
          refine ⟨⟨hx, fun j hj => hz j ?_⟩,hz i hi⟩
          exact fun hj' => hj (Finset.mem_insert_of_mem hj')
      have e : (T ⊓ copies B r).map L = T.map L ⊓ B := by
        apply le_antisymm
        · rintro _ ⟨x,⟨hx,hb⟩,rfl⟩
          exact ⟨⟨x,hx,rfl⟩,hb i⟩
        · rintro _ ⟨⟨x,hx,rfl⟩,hb⟩
          obtain ⟨hs,hz⟩ := (ht x).mp hx
          refine ⟨fun j => P (x j), ⟨(ht _).mpr ⟨h x hs,?_⟩, fun j => prange _⟩,
            pfix (x i) hb⟩
          intro j hj
          rw [hz j hj,map_zero]
      have hm := hu (insert i I)ᶜ i T (fun x => by simpa only [Finset.mem_compl] using ht x)
      have hk := ih _ ht'
      have a := image_rank L (T ⊓ copies B r)
      rw [e,inf_right_comm] at a
      rw [← a, ← image_rank L T, Nat.mul_add, Nat.mul_add, hk]
      exact congrArg (fun k => k + n * finrank ℚ ↥(T ⊓ LinearMap.ker L)) hm
  exact aux Finset.univ S (fun x => by simp)

#print axioms diagonal_rank

/-- A single projection preserving every marked space. -/
def Retracts (A : ι → Submodule ℚ V) (B : Submodule ℚ V) : Prop :=
  ∃ P : V →ₗ[ℚ] V, (∀ j, ∀ x ∈ A j, P x ∈ A j) ∧
    (∀ x ∈ B, P x = x) ∧ (∀ x, P x ∈ B)

def balanced (B U : Submodule ℚ V) : Prop :=
  finrank ℚ V * finrank ℚ ↥(U ⊓ B) = finrank ℚ B * finrank ℚ U

theorem recover {A : ι → Submodule ℚ V} {B W U : Submodule ℚ V} (hb : Retracts A B)
    (hw : Stable A W) (hu : Stable A U) (ew : balanced B W)
    (el : balanced B (W ⊓ U)) (eh : balanced B (W ⊔ U)) : balanced B U := by
  obtain ⟨P,hP,hf,hr⟩ := hb
  have hi : (W ⊓ B) ⊓ (U ⊓ B) = (W ⊓ U) ⊓ B := by
    rw [inf_assoc, inf_left_comm B U, inf_idem, inf_assoc]
  have hs : (W ⊓ B) ⊔ (U ⊓ B) = (W ⊔ U) ⊓ B := by
    refine le_antisymm (le_inf (sup_le_sup inf_le_left inf_le_left)
      (sup_le inf_le_right inf_le_right)) ?_
    rintro x ⟨h,hx⟩
    obtain ⟨w,w₀,u,u₀,rfl⟩ := Submodule.mem_sup.mp h
    exact Submodule.mem_sup.mpr ⟨P w,⟨hw P hP w w₀,hr w⟩,P u,
      ⟨hu P hP u u₀,hr u⟩,by rw [← map_add,hf _ hx]⟩
  have h := Submodule.finrank_sup_add_finrank_inf_eq (W ⊓ B) (U ⊓ B)
  rw [hi, hs] at h
  have x := congrArg (fun n => finrank ℚ V * n) h
  have y := congrArg (fun n => finrank ℚ B * n) (Submodule.finrank_sup_add_finrank_inf_eq W U)
  simp only [Nat.mul_add] at x y
  unfold balanced at *
  omega

theorem finite_chain (A : ι → Submodule ℚ V) (T : Submodule ℚ V) (ht : Stable A T) :
    ∃ F : Finset (Submodule ℚ V), F.card ≤ finrank ℚ T ∧
      (∀ U ∈ F, Stable A U ∧ U ≤ T) ∧
      (∀ U ∈ F, ∀ W ∈ F, U ≤ W ∨ W ≤ U) ∧
      ∀ B, Retracts A B → (∀ U ∈ F, balanced B U) →
        ∀ U, Stable A U → U ≤ T → balanced B U := by
  classical
  induction hn : finrank ℚ T using Nat.strong_induction_on generalizing T with
  | h n ih =>
    by_cases hz : T = ⊥
    · refine ⟨∅,by simp,by simp,by simp,?_⟩
      intro B _ _ U _ h
      rw [hz] at h
      rw [eq_bot_iff.mpr h]; simp [balanced]
    let q := fun i => ∃ W : Submodule ℚ V, Stable A W ∧ W < T ∧ finrank ℚ W = i
    have base : q 0 := by
      refine ⟨⊥,?_,bot_lt_iff_ne_bot.mpr hz,by simp⟩
      intro P _ x hx
      simp only [Submodule.mem_bot] at *
      rw [hx,map_zero]
    obtain ⟨W,hw,hlt,hr⟩ := Nat.findGreatest_spec (Nat.zero_le n) base
    have hl := Submodule.finrank_lt_finrank_of_lt hlt
    obtain ⟨F,hF,hst,ho,hpass⟩ := ih (finrank ℚ W) (by omega) W hw rfl
    refine ⟨insert T F, (Finset.card_insert_le _ _).trans (by omega),?_,?_,?_⟩
    · intro U h
      rcases Finset.mem_insert.mp h with rfl|h'
      · exact ⟨ht,le_rfl⟩
      · exact ⟨(hst _ h').1, (hst _ h').2.trans hlt.le⟩
    · intro U h V h'
      rcases Finset.mem_insert.mp h with rfl|hm <;> rcases Finset.mem_insert.mp h' with rfl|hnm
      · exact Or.inl le_rfl
      · exact Or.inr ((hst _ hnm).2.trans hlt.le)
      · exact Or.inl ((hst _ hm).2.trans hlt.le)
      · exact ho _ hm _ hnm
    intro B hb h U hu hut
    have pass := hpass B hb (fun X hx => h X (Finset.mem_insert_of_mem hx))
    by_cases he : U ≤ W
    · exact pass U hu he
    have eq : W ⊔ U = T := by
      by_contra hne
      have lt : W < W ⊔ U := lt_of_le_not_ge le_sup_left (fun e => he (le_sup_right.trans e))
      have st : Stable A (W ⊔ U) := by
        intro P hp x hx
        obtain ⟨w,h₁,u,h₂,rfl⟩ := Submodule.mem_sup.mp hx
        rw [map_add]
        exact Submodule.mem_sup.mpr ⟨_,hw P hp w h₁,_,hu P hp u h₂,rfl⟩
      have gt := Submodule.finrank_lt_finrank_of_lt lt
      have sub := sup_le hlt.le hut
      have bound := Submodule.finrank_mono sub
      apply Nat.findGreatest_is_greatest (P:=q) (n:=n) (k:=finrank ℚ ↥(W ⊔ U))
        (by omega) (by omega)
      exact ⟨_,st,lt_of_le_of_ne sub hne,rfl⟩
    have si : Stable A (W ⊓ U) :=
      fun P hP x hx => ⟨hw P hP x hx.1,hu P hP x hx.2⟩
    exact recover hb hw hu (pass W hw le_rfl) (pass _ si inf_le_left)
      (by rw [eq]; exact h T (Finset.mem_insert_self _ _))

#print axioms finite_chain


/-- Families preserved by the diagonal action of every endomorphism of
the arrangement. This includes all iterated rational matrix constructions. -/
def ClosedTuple (A : ι → Submodule ℚ V) (S : Submodule ℚ (r → V)) : Prop :=
  ∀ P : V →ₗ[ℚ] V, (∀ j, ∀ x ∈ A j, P x ∈ A j) →
    ∀ x ∈ S, (fun i => P (x i)) ∈ S

def AllRanks (A : ι → Submodule ℚ V) (B : Submodule ℚ V) : Prop :=
  ∀ {r : Type} [Fintype r] (S : Submodule ℚ (r → V)), ClosedTuple A S → exactRank B S

section Closure
omit [FiniteDimensional ℚ V]
variable {A : ι → Submodule ℚ V} {S T : Submodule ℚ (r → V)}
theorem ClosedTuple.inf (s : ClosedTuple A S) (t : ClosedTuple A T) :
    ClosedTuple A (S ⊓ T) :=
  fun P hP x hx => ⟨s P hP x hx.1,t P hP x hx.2⟩

theorem ClosedTuple.sup (s : ClosedTuple A S) (t : ClosedTuple A T) :
    ClosedTuple A (S ⊔ T) := by
  intro P hP x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  exact Submodule.mem_sup.mpr ⟨_,s P hP y hy,_,t P hP z hz,by ext; simp⟩

theorem row_commutes [Fintype t] (P : V →ₗ[ℚ] V) (M : r → t → ℚ) (x : t → V) :
    matrix M (fun i => P (x i)) = fun j => P (matrix M x j) := by
  ext
  simp [matrix,map_sum]

theorem ClosedTuple.image [Fintype t] {U : Submodule ℚ (t → V)} (s : ClosedTuple A U)
    (M : r → t → ℚ) : ClosedTuple A (U.map (matrix M)) := by
  rintro P hP _ ⟨x,hx,rfl⟩
  exact ⟨_,s P hP x hx,row_commutes P M x⟩

theorem ClosedTuple.preimage [Fintype t] (s : ClosedTuple A S)
    (M : r → t → ℚ) : ClosedTuple A (S.comap (matrix M)) := by
  intro P hP x hx
  rw [Submodule.mem_comap,row_commutes]
  exact s P hP _ hx
end Closure

omit [FiniteDimensional ℚ V] in
theorem all_tests {A : ι → Submodule ℚ V} {B : Submodule ℚ V}
    (h : AllRanks A B) : Tests A B := by
  intro r t _ _ M D hD
  have hi : ClosedTuple A (⊤ : Submodule ℚ (t → V)) := fun _ _ _ _ => Submodule.mem_top
  have hd : ClosedTuple A (box D) := by
    intro P hP x hx j
    have hj := hx j
    change P (x j) ∈ D j
    rcases hD j with h|⟨i,h⟩
    · rw [h, Submodule.mem_bot] at hj ⊢
      rw [hj, map_zero]
    · rw [h] at hj ⊢
      exact hP i _ hj
  exact ⟨h _ hi, h _ hd, h _ (hd.preimage M), h _ ((hi.image M).sup hd)⟩

theorem stable_to_all {A : ι → Submodule ℚ V} {B : Submodule ℚ V}
    (hb : Retracts A B) (hs : ∀ U, Stable A U → balanced B U) : AllRanks A B := by
  obtain ⟨P,hP,hf,hr⟩ := hb
  intro r _ S hS
  apply diagonal_rank P S (hS P hP) B hf hr
  intro I i T hT
  apply hs
  rintro Q hQ _ ⟨x,hx,rfl⟩
  obtain ⟨h₁,h₂⟩ := (hT x).mp hx
  exact ⟨_,(hT _).mpr ⟨hS Q hQ x h₁,fun j hj => by rw [h₂ j hj, map_zero]⟩,rfl⟩

theorem tests_all [Fintype ι] {A : ι → Submodule ℚ V} {B : Submodule ℚ V}
    (h : Tests A B) : AllRanks A B := by
  obtain ⟨P,hp,ha⟩ := projection h
  refine stable_to_all ?_ (fun _ hu => stable_test h hu)
  refine ⟨B.subtype.comp P,ha,?_,fun x => (P x).property⟩
  intro x hx
  exact congrArg B.subtype (hp ⟨x,hx⟩)

/-- One finite chain works for every spectator. The upper bound on its
size is the dimension of the original rational space, independently of
the arities or number of matrix expressions to be tested. -/
theorem finite_independence [Fintype ι] (A : ι → Submodule ℚ V) :
    ∃ F : Finset (Submodule ℚ V), F.card ≤ finrank ℚ V ∧
      (∀ U ∈ F, Stable A U) ∧ (∀ U ∈ F, ∀ W ∈ F, U ≤ W ∨ W ≤ U) ∧
      ∀ B, (Tests A B ↔ AllRanks A B) ∧
        (AllRanks A B ↔ Retracts A B ∧ ∀ U ∈ F, balanced B U) := by
  obtain ⟨F,hF,hst,ho,hpass⟩ := finite_chain A ⊤ (fun _ _ _ _ => Submodule.mem_top)
  rw [finrank_top] at hF
  refine ⟨F,hF,fun U h => (hst U h).1,ho,?_⟩
  intro B
  refine ⟨⟨tests_all,all_tests⟩,?_,?_⟩
  · intro hall
    have h : Tests A B := all_tests hall
    obtain ⟨P,hp,ha⟩ := projection h
    refine ⟨⟨B.subtype.comp P,ha,?_,fun x => (P x).property⟩,
      fun U hu => stable_test h (hst U hu).1⟩
    intro x hx
    exact congrArg B.subtype (hp ⟨x,hx⟩)
  · rintro ⟨hb,ht⟩
    exact stable_to_all hb (fun U hu => hpass B hb ht U hu le_top)

#print axioms ClosedTuple.inf
#print axioms ClosedTuple.sup
#print axioms ClosedTuple.image
#print axioms ClosedTuple.preimage
#print axioms finite_independence

/-!
# Independence from a split singleton by column pivots

Adapted from SevenModel (Graviterra.Seven.Independence). A single decomposition is fixed for all cuts
in the two given expressions. Every plane input is invariant under each bin
projection and each spectator input is a union of bins. The column pivot of the
box product is the plane expression restricted to the spectator pivot.
-/

namespace FiniteBox

variable {W : Type} [AddCommGroup W] [Module ℚ W]
variable {α β J : Type} {a b : ℕ}

abbrev Space (V : Type) [AddCommGroup V] [Module ℚ V] (n : ℕ) :=
  Submodule ℚ (Fin n → V)

/-- A rational matrix acting on tuples of elements of the ambient space. -/
def matrix (A : Fin b → Fin a → ℚ) : (Fin a → W) →ₗ[ℚ] (Fin b → W) where
  toFun x j := ∑ i, A j i • x i
  map_add' x y := by
    ext j
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext j
    simp only [RingHom.id_apply, Pi.smul_apply, Finset.smul_sum, smul_comm c]

/-- Finite constructions on the cuts listed in α. Arity is unrestricted. -/
inductive Expr (α : Type) : ℕ → Type
  | cut (i : α) : Expr α 1
  | zero {n} : Expr α n
  | full {n} : Expr α n
  | meet {n} (e f : Expr α n) : Expr α n
  | join {n} (e f : Expr α n) : Expr α n
  | push {k n} (A : Fin n → Fin k → ℚ) (e : Expr α k) : Expr α n
  | pull {k n} (A : Fin k → Fin n → ℚ) (e : Expr α k) : Expr α n

def eval (C : α → Submodule ℚ W) : {n : ℕ} → Expr α n → Space W n
  | _, .cut i => (C i).comap (LinearMap.proj (0 : Fin 1))
  | _, .zero => ⊥
  | _, .full => ⊤
  | _, .meet e f => eval C e ⊓ eval C f
  | _, .join e f => eval C e ⊔ eval C f
  | _, .push A e => (eval C e).map (matrix A)
  | _, .pull A e => (eval C e).comap (matrix A)

theorem matrix_natural (A : Fin b → Fin a → ℚ) (g : W →ₗ[ℚ] W) (x : Fin a → W) :
    matrix A (g ∘ x) = g ∘ matrix A x := by
  ext j
  simp [matrix, Function.comp_def, map_sum]

theorem preserve (C : α → Submodule ℚ W) (g : W →ₗ[ℚ] W)
    (hg : ∀ i v, v ∈ C i → g v ∈ C i) (e : Expr α a)
    {x : Fin a → W} (hx : x ∈ eval C e) : g ∘ x ∈ eval C e := by
  induction e with
  | cut i => exact hg i _ hx
  | zero =>
    change x = 0 at hx
    change g ∘ x = 0
    ext j
    simp [hx]
  | full => trivial
  | meet e f he hf => exact ⟨he hx.1, hf hx.2⟩
  | join e f he hf =>
    rw [eval, Submodule.mem_sup] at hx ⊢
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    exact ⟨_, he hu, _, hf hv, by ext j; simp⟩
  | push A e he =>
    rw [eval, Submodule.mem_map] at hx ⊢
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨_, he hy, matrix_natural A g y⟩
  | pull A e he =>
    rw [eval, Submodule.mem_comap, matrix_natural]
    exact he hx

/-- A finite splitting of the identity into bin projections. -/
structure Bins (J W : Type) [Fintype J] [AddCommGroup W] [Module ℚ W] where
  proj : J → W →ₗ[ℚ] W
  fixed : ∀ j x, proj j (proj j x) = proj j x
  separate : ∀ j k, j ≠ k → ∀ x, proj j (proj k x) = 0
  total : ∀ x, (∑ j, proj j x) = x

variable [Fintype J] (P : Bins J W)

/-- Any collection of bins, regarded as a subspace. -/
def mask (u : J → Prop) : Submodule ℚ W where
  carrier := {x | ∀ j, ¬u j → P.proj j x = 0}
  add_mem' := by
    intro x y hx hy j h
    simp [hx j h, hy j h]
  zero_mem' := by intro j _; exact map_zero _
  smul_mem' := by
    intro c x hx j h
    simp [hx j h]

theorem projected (u : J → Prop) {j : J} (hj : u j) (x : W) :
    P.proj j x ∈ mask P u := by
  intro k hk
  exact P.separate k j (fun h => hk (h.symm ▸ hj)) x

/-- The endomorphism acts within one bin. -/
def localMap (j : J) (φ : W →ₗ[ℚ] ℚ) (v : W) : W →ₗ[ℚ] W :=
  (φ.comp (P.proj j)).smulRight (P.proj j v)

theorem local_preserve (j : J) (φ : W →ₗ[ℚ] ℚ) (v : W)
    (u : J → Prop) (x : W) (hx : x ∈ mask P u) :
    localMap P j φ v x ∈ mask P u := by
  change φ (P.proj j x) • P.proj j v ∈ mask P u
  by_cases hj : u j
  · exact (mask P u).smul_mem _ (projected P u hj v)
  · simp [hx j hj]

/-- A pivot is the set of possible values at a column with all earlier columns zero. -/
def prefixZero {V : Type} [AddCommGroup V] [Module ℚ V] (S : Space V b) (k : ℕ) :
    Space V b where
  carrier := {x | x ∈ S ∧ ∀ j : Fin b, j.val < k → x j = 0}
  zero_mem' := ⟨S.zero_mem, by simp⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨S.add_mem hx.1 hy.1, fun j h => by simp [hx.2 j h, hy.2 j h]⟩
  smul_mem' := by
    intro c x hx
    exact ⟨S.smul_mem _ hx.1, fun j h => by simp [hx.2 j h]⟩

def pivot {V : Type} [AddCommGroup V] [Module ℚ V] (S : Space V b) (k : Fin b) :
    Submodule ℚ V := (prefixZero S k.val).map (LinearMap.proj k)

/-- The columns satisfy S and the rows satisfy T. -/
def box (S : Space W a) (T : Space W b) : Space (Fin a → W) b where
  carrier := {x | (∀ k, x k ∈ S) ∧ ∀ i, (fun k => x k i) ∈ T}
  zero_mem' := ⟨fun _ => S.zero_mem, fun _ => T.zero_mem⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨fun k => S.add_mem (hx.1 k) (hy.1 k), fun i => T.add_mem (hx.2 i) (hy.2 i)⟩
  smul_mem' := by
    intro c x hx
    exact ⟨fun k => S.smul_mem c (hx.1 k), fun i => T.smul_mem c (hx.2 i)⟩

def restrictTo (S : Space W a) (K : Submodule ℚ W) : Space W a where
  carrier := {y | y ∈ S ∧ ∀ i, y i ∈ K}
  zero_mem' := ⟨S.zero_mem, fun _ => K.zero_mem⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨S.add_mem hx.1 hy.1, fun i => K.add_mem (hx.2 i) (hy.2 i)⟩
  smul_mem' := by
    intro c x hx
    exact ⟨S.smul_mem c hx.1, fun i => K.smul_mem c (hx.2 i)⟩

section PivotProof

variable (C : α → Submodule ℚ W) (d : β → J → Prop)
    (e : Expr α a) (f : Expr β b)
    (hC : ∀ j i x, x ∈ C i → P.proj j x ∈ C i)

def enabled (T : Space W b) (k : Fin b) (j : J) : Prop :=
  ∃ x ∈ pivot T k, P.proj j x ≠ 0

/-- Every enabled spectator pivot has one scalar witness that works for
all vectors in the corresponding bin simultaneously. -/
theorem scalarWitness (k : Fin b) (j : J)
    (h : enabled P (eval (mask P ∘ d) f) k j) :
    ∃ c : Fin b → ℚ, c k = 1 ∧ (∀ l, l < k → c l = 0) ∧
      ∀ v : W, (fun l => c l • P.proj j v) ∈ eval (mask P ∘ d) f := by
  obtain ⟨x, ⟨y, hy, rfl⟩, hn⟩ := h
  change P.proj j (y k) ≠ 0 at hn
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℚ hn
  refine ⟨fun l => φ (P.proj j (y l)), hφ, ?_, ?_⟩
  · intro l hl
    simp [hy.2 l hl]
  · intro v
    exact preserve _ (localMap P j φ v)
      (fun i => local_preserve P j φ v (d i)) f hy.1

/-- The pivot of an arbitrary spectator expression consists of whole bins. -/
theorem spectatorPivot (k : Fin b) :
    pivot (eval (mask P ∘ d) f) k =
      mask P (enabled P (eval (mask P ∘ d) f) k) := by
  ext x
  constructor
  · intro hx j hj
    exact by_contra fun h => hj ⟨x, hx, h⟩
  · intro hx
    rw [← P.total x]
    apply Submodule.sum_mem
    intro j _
    by_cases h : enabled P (eval (mask P ∘ d) f) k j
    · obtain ⟨c, hk, hl, hc⟩ := scalarWitness P d f k j h
      exact ⟨_, ⟨hc x, fun l hlt => by simp [hl l hlt]⟩, by simp [hk]⟩
    · rw [hx j h]
      exact Submodule.zero_mem _

theorem boxPivot_le (S : Space W a) (T : Space W b) (k : Fin b) :
    pivot (box S T) k ≤ restrictTo S (pivot T k) := by
  rintro x ⟨z, hz, rfl⟩
  refine ⟨hz.1.1 k, fun i => ⟨fun l => z l i, ⟨hz.1.2 i, ?_⟩, rfl⟩⟩
  intro l hl
  exact congrFun (hz.2 l hl) i

include hC in
/-- The reverse inclusion is constructive. On each enabled bin the lift
is a rank-one array, with arbitrary inputs on the plane side. -/
theorem boxPivot (k : Fin b) :
    pivot (box (eval C e) (eval (mask P ∘ d) f)) k =
      restrictTo (eval C e) (pivot (eval (mask P ∘ d) f) k) := by
  apply le_antisymm (boxPivot_le _ _ _)
  intro x hx
  have hsum : (∑ j, P.proj j ∘ x) = x := by ext i; simp [Finset.sum_apply, P.total]
  rw [← hsum]
  apply Submodule.sum_mem
  intro j _
  by_cases h : enabled P (eval (mask P ∘ d) f) k j
  · obtain ⟨c, hk, hl, hc⟩ := scalarWitness P d f k j h
    let z : Fin b → Fin a → W := fun l i => c l • P.proj j (x i)
    refine ⟨z, ⟨⟨?_, fun i => hc (x i)⟩, ?_⟩, ?_⟩
    · intro l
      exact (eval C e).smul_mem (c l) (preserve C (P.proj j) (hC j) e hx.1)
    · intro l hlt
      ext i
      simp [z, hl l hlt]
    · ext i
      simp [z, hk]
  · have hz : P.proj j ∘ x = 0 := by
      ext i
      exact by_contra fun h' => h ⟨x i, hx.2 i, h'⟩
    rw [hz]
    exact Submodule.zero_mem _

end PivotProof

theorem rankSum {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (S : Space V b) :
    finrank ℚ S = ∑ k : Fin b, finrank ℚ (pivot S k) := by
  have start : prefixZero S 0 = S := by
    ext x
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, by simp⟩⟩
  have finish : prefixZero S b = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    exact funext fun i => hx.2 i i.isLt
  have step (k : Fin b) :
      prefixZero S k.val ⊓ LinearMap.ker (LinearMap.proj k) = prefixZero S (k.val + 1) := by
    ext x
    change (x ∈ prefixZero S k.val ∧ x k = 0) ↔ _
    constructor
    · rintro ⟨hx, hxk⟩
      refine ⟨hx.1, fun i hi => ?_⟩
      by_cases he : i = k
      · exact he.symm ▸ hxk
      · exact hx.2 i (by omega)
    · intro hx
      exact ⟨⟨hx.1, fun i hlt => hx.2 i (by omega)⟩, hx.2 k (by omega)⟩
  let g (i : ℕ) := if h : i < b then finrank ℚ (pivot S ⟨i,h⟩) else 0
  have aux (n : ℕ) (hn : n ≤ b) :
      finrank ℚ S = ∑ i ∈ Finset.range n, g i + finrank ℚ (prefixZero S n) := by
    induction n with
    | zero => rw [start]; simp
    | succ n ih =>
      have h := image_rank (LinearMap.proj (⟨n,hn⟩ : Fin b)) (prefixZero S n)
      rw [step ⟨n,hn⟩] at h
      change finrank ℚ (pivot S ⟨n,hn⟩) + finrank ℚ (prefixZero S (n+1)) = _ at h
      rw [Finset.sum_range_succ,show g n = finrank ℚ (pivot S ⟨n,hn⟩) by unfold g; rw [dif_pos (show n < b from hn)]]
      have := ih (by omega)
      omega
  have hn := aux b le_rfl
  rw [finish,← Fin.sum_univ_eq_sum_range g b] at hn
  simpa [g] using hn

variable [FiniteDimensional ℚ W]

theorem box_law (C : α → Submodule ℚ W) (d : β → J → Prop)
    (e : Expr α a) (f : Expr β b)
    (hC : ∀ j i x, x ∈ C i → P.proj j x ∈ C i)
    (h : ∀ u : J → Prop, AllRanks C (mask P u)) :
    finrank ℚ W * finrank ℚ (box (eval C e) (eval (mask P ∘ d) f)) =
      finrank ℚ (eval C e) * finrank ℚ (eval (mask P ∘ d) f) := by
  rw [rankSum (box _ _),rankSum (eval (mask P ∘ d) f),Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [boxPivot P C d e f hC k,spectatorPivot P d f k,mul_comm (finrank ℚ (eval C e))]
  exact h _ (eval C e) (fun g hg _ hx => preserve C g hg e hx)

#print axioms box_law



omit [FiniteDimensional ℚ W] in
theorem retract_mask (C : α → Submodule ℚ W) (hC : ∀ j i x, x ∈ C i → P.proj j x ∈ C i)
    (u : J → Prop) : Retracts C (mask P u) := by
  classical
  let I := Finset.univ.filter u
  refine ⟨∑ j ∈ I, P.proj j,?_,?_,?_⟩
  · intro i x hx
    rw [LinearMap.sum_apply]
    exact (C i).sum_mem (fun j _ => hC j i x hx)
  · intro x hx
    rw [LinearMap.sum_apply]
    exact (Finset.sum_subset (Finset.subset_univ I) (fun j hj hn =>
      hx j (fun hu => hn (Finset.mem_filter.mpr ⟨hj,hu⟩)))).trans (P.total x)
  · intro x
    rw [LinearMap.sum_apply]
    exact (mask P u).sum_mem (fun j hj => projected P u (Finset.mem_filter.mp hj).2 x)

theorem mask_rank (U : Submodule ℚ W) (hu : ∀ j x, x ∈ U → P.proj j x ∈ U) (I : Finset J) :
    finrank ℚ ↥(U ⊓ mask P (fun j => j ∈ I)) =
      ∑ j ∈ I, finrank ℚ ↥(U ⊓ LinearMap.range (P.proj j)) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have hz : mask P (fun j => j ∈ (∅ : Finset J)) = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      rw [Submodule.mem_bot,← P.total x]
      exact Finset.sum_eq_zero (fun j _ => hx j (Finset.notMem_empty j))
    rw [hz,inf_bot_eq,finrank_bot,Finset.sum_empty]
  | @insert j I hj ih =>
    let A := U ⊓ LinearMap.range (P.proj j)
    let B := U ⊓ mask P (fun k => k ∈ I)
    have dis : A ⊓ B = ⊥ := by
      apply eq_bot_iff.mpr
      rintro x ⟨⟨_,⟨y,rfl⟩⟩,_,hx⟩
      exact (P.fixed j y).symm.trans (hx j hj)
    have eq : U ⊓ mask P (fun k => k ∈ insert j I) = A ⊔ B := by
      apply le_antisymm
      · rintro x ⟨h,hx⟩
        refine Submodule.mem_sup.mpr ⟨P.proj j x,⟨hu j x h, x,rfl⟩,x-P.proj j x,
          ⟨U.sub_mem h (hu j x h),?_⟩,add_sub_cancel _ _⟩
        intro k hk
        rw [map_sub]
        by_cases e : k = j
        · rw [e,P.fixed,sub_self]
        rw [P.separate k j e,hx k (by simp [e,hk]),sub_zero]
      · apply sup_le
        · rintro x ⟨h,⟨y,rfl⟩⟩
          exact ⟨h,projected P _ (Finset.mem_insert_self j I) y⟩
        · rintro x ⟨h,hx⟩
          exact ⟨h,fun k hk => hx k (fun e => hk (Finset.mem_insert_of_mem e))⟩
    have e := Submodule.finrank_sup_add_finrank_inf_eq A B
    rw [dis,finrank_bot,add_zero] at e
    rw [eq,e,Finset.sum_insert hj,← ih]

/-- A fixed finite chain and one check per chain entry per spectator bin
suffice for arbitrary rational matrix operations on both sides. -/
theorem finite_box [Fintype α] (C : α → Submodule ℚ W) :
    ∃ F : Finset (Submodule ℚ W), F.card ≤ finrank ℚ W ∧
      (∀ U ∈ F, Stable C U) ∧ (∀ U ∈ F, ∀ V ∈ F, U ≤ V ∨ V ≤ U) ∧
      ∀ {J : Type} [Fintype J] (Q : Bins J W),
      (∀ j i x, x ∈ C i → Q.proj j x ∈ C i) →
      (∀ j U, U ∈ F → balanced (LinearMap.range (Q.proj j)) U) →
      ∀ {β : Type} (d : β → J → Prop) {a b : ℕ} (e : Expr α a) (f : Expr β b),
        finrank ℚ W * finrank ℚ (box (eval C e) (eval (mask Q ∘ d) f)) =
          finrank ℚ (eval C e) * finrank ℚ (eval (mask Q ∘ d) f) := by
  classical
  obtain ⟨F,hF,hst,ho,hpass⟩ := finite_independence C
  refine ⟨F,hF,hst,ho,?_⟩
  intro J _ Q hC h β d a b e f
  apply box_law Q C d e f hC
  intro u
  refine (hpass _).2.mpr ⟨retract_mask Q C hC u,?_⟩
  intro U hU
  let I := Finset.univ.filter u
  have eq : u = fun j => j ∈ I := by ext; simp [I]
  have hm := mask_rank Q ⊤ (fun _ _ _ => Submodule.mem_top) I
  rw [top_inf_eq] at hm
  unfold balanced
  rw [eq,hm,mask_rank Q U (fun j => hst U hU _ (hC j)),Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [top_inf_eq]
  exact h j U hU

#print axioms finite_box



theorem bin_sum (U : Submodule ℚ W) (hu : ∀ j x, x ∈ U → P.proj j x ∈ U) :
    finrank ℚ U = ∑ j, finrank ℚ ↥(U ⊓ LinearMap.range (P.proj j)) := by
  have e : mask P (fun k => k ∈ Finset.univ) = ⊤ := by
    apply top_unique
    exact fun x _ k hk => (hk (Finset.mem_univ k)).elim
  have h := mask_rank P U hu Finset.univ
  rwa [e,inf_top_eq] at h

/-- Proportional intersections alone force bin projections to preserve U. -/
theorem preserve_of_counts (U : Submodule ℚ W)
    (h : ∀ j, balanced (LinearMap.range (P.proj j)) U) :
    ∀ j x, x ∈ U → P.proj j x ∈ U := by
  by_cases hw : finrank ℚ W = 0
  · haveI := finrank_zero_iff.mp hw
    intro j x _
    rw [Subsingleton.elim (P.proj j x) 0]
    exact U.zero_mem
  let L : Submodule ℚ W := U ⊓ ⨅ j, U.comap (P.proj j)
  have hp (j : J) (x : W) (hx : x ∈ L) : P.proj j x ∈ U :=
    (Submodule.mem_iInf _).mp hx.2 j
  have hh (j : J) (x : W) (hx : x ∈ U) (he : P.proj j x = x) : x ∈ L := by
    refine ⟨hx,(Submodule.mem_iInf _).mpr fun i => ?_⟩
    change P.proj i x ∈ U
    by_cases e : i = j
    · rwa [e,he]
    rw [← he,P.separate i j e]
    exact U.zero_mem
  have eq (j : J) : L ⊓ LinearMap.range (P.proj j) = U ⊓ LinearMap.range (P.proj j) := by
    apply le_antisymm (inf_le_inf_right _ inf_le_left)
    rintro x ⟨hx,⟨y,rfl⟩⟩
    exact ⟨hh j _ hx (P.fixed j y),y,rfl⟩
  have n := bin_sum P ⊤ (fun _ _ _ => Submodule.mem_top)
  rw [finrank_top] at n
  have ne : finrank ℚ W = ∑ j, finrank ℚ (LinearMap.range (P.proj j)) := by
    rw [n]
    apply Finset.sum_congr rfl
    intro j _
    rw [top_inf_eq]
  have e : L = U := by
    apply Submodule.eq_of_le_of_finrank_eq inf_le_left
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hw)
    rw [bin_sum P L (fun j x hx => hh j _ (hp j x hx) (P.fixed j x)),Finset.mul_sum]
    conv_rhs => rw [ne,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [eq]
    exact h j
  rwa [e] at hp

/-- Exact independence against each available bin is equivalent to
preservation and finitely many rank equations. The same chain works
simultaneously for every choice of decomposition. -/
theorem bin_criterion [Fintype α] (C : α → Submodule ℚ W) :
    ∃ F : Finset (Submodule ℚ W), F.card ≤ finrank ℚ W ∧
      (∀ U ∈ F, Stable C U) ∧ (∀ U ∈ F, ∀ V ∈ F, U ≤ V ∨ V ≤ U) ∧
      ∀ {J : Type} [Fintype J] (Q : Bins J W),
      (∀ j, Tests C (LinearMap.range (Q.proj j))) ↔
      (∀ j i x, x ∈ C i → Q.proj j x ∈ C i) ∧
        ∀ j U, U ∈ F → balanced (LinearMap.range (Q.proj j)) U := by
  obtain ⟨F,hF,hst,ho,hpass⟩ := finite_independence C
  refine ⟨F,hF,hst,ho,?_⟩
  intro J _ Q
  constructor
  · intro tests
    constructor
    · intro j i
      exact preserve_of_counts Q (C i)
        (fun k => stable_test (tests k) (fun _ h => h i)) j
    · exact fun j U h => stable_test (tests j) (hst U h)
  · rintro ⟨hc,ht⟩ j
    refine (hpass _).1.mpr ((hpass _).2.mpr ⟨?_,ht j⟩)
    refine ⟨Q.proj j,hc j,?_,fun x => ⟨x,rfl⟩⟩
    rintro x ⟨y,rfl⟩
    exact Q.fixed j y

theorem minimum_layer {B U V : Submodule ℚ W} (hB : 0 < finrank ℚ B)
    (hU : balanced B U) (hV : balanced B V) (h : U < V) :
    finrank ℚ W ≤ finrank ℚ B * (finrank ℚ V - finrank ℚ U) := by
  have e := Submodule.finrank_lt_finrank_of_lt h
  unfold balanced at *
  rw [Nat.mul_sub,← hV,← hU,← Nat.mul_sub]
  have hl := Nat.mul_lt_mul_of_pos_left e hB
  rw [← hU,← hV] at hl
  exact Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt (Nat.lt_of_mul_lt_mul_left hl))

#print axioms bin_criterion
#print axioms minimum_layer

end FiniteBox

end
end Graviterra.RationalSplit
