import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefGraphClassify

/-! # The finite spectral condition as a polynomial operator identity -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter Refocus Endpoint SpringRange
open scoped Topology InnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {F G H : X → X} {U V Z : X → ℝ}
  {A P T D : X →L[ℝ] X} {L : Set ℝ} {h τ : ℝ}
variable {Y ι : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [Fintype ι] {J : ι → X →L[ℝ] Y}
variable {p : ι → Stretch} {Ω : Type}
variable {C : ι → Y →L[ℝ] Y}

namespace Graph

/-- Product of the shifted acceleration operators for the finite list of
allowed squared frequencies. The empty product is the identity. -/
def factors (P : X →L[ℝ] X) : List ℝ → X →L[ℝ] X
  | [] => ContinuousLinearMap.id ℝ X
  | a::s => (P + a • ContinuousLinearMap.id ℝ X).comp (factors P s)

omit [FiniteDimensional ℝ X] in
theorem root {x : X} {a : ℝ} (hx : x ≠ 0) (he : P x = a • x) (s : List ℝ) :
    factors P s x = 0 ↔ -a ∈ s := by
  have val (t : List ℝ) : factors P t x = (t.map (fun b => a+b)).prod • x := by
    induction t with
    | nil => simp [factors]
    | cons b t ih =>
      simp only [factors,ContinuousLinearMap.comp_apply,ih,ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,map_smul,he,
        List.map_cons,List.prod_cons]
      module
  rw [val,smul_eq_zero,or_iff_left hx,List.prod_eq_zero_iff]
  simp only [List.mem_map]
  constructor
  · rintro ⟨b,hb,e⟩
    rwa [show -a = b by linarith]
  exact fun h => ⟨-a,h,add_neg_cancel _⟩

def Test (A T : X →L[ℝ] X) (L : Set ℝ) (P : X →L[ℝ] X)
    (s : Bool → List ℝ) : Prop :=
  ∀ b, ∀ x ∈ block A T L b, P x ∈ block A T L b ∧ factors P (s b) x = 0

theorem test_iff (hp : P.toLinearMap.IsSymmetric) (s : Bool → List ℝ) :
    Test A T L P s ↔ Allowed A T L P (fun b => {a | a ∈ s b}) := by
  constructor
  · intro h b
    refine ⟨fun x hx => (h b x hx).1,?_⟩
    intro d hd hu a he
    have nz : d ≠ 0 := by rintro rfl; simp at hu
    exact (root nz he _).mp (h b d hd).2
  intro h b x hx
  refine ⟨(h b).1 x hx,?_⟩
  let E := block A T L b
  have inv : ∀ d ∈ E, P.toLinearMap d ∈ E := (h b).1
  let sym := hp.restrict_invariant inv
  let B := sym.eigenvectorBasis rfl
  have kill (i) : factors P (s b) (B i : X) = 0 := by
    have eig : P (B i : X) = sym.eigenvalues rfl i • (B i : X) :=
      congrArg E.subtype (sym.apply_eigenvectorBasis rfl i)
    have hu : ⟪(B i : X),(B i : X)⟫_ℝ = 1 := B.inner_eq_one i
    have nz : (B i : X) ≠ 0 := fun e => by simp [e] at hu
    exact (root nz eig _).mpr ((h b).2 _ (B i).property hu _ eig)
  let z : E := ⟨x,hx⟩
  have eq : ∑ i, ⟪B i,z⟫_ℝ • (B i : X) = x := by
    simpa only [map_sum,map_smul] using congrArg E.subtype (B.sum_repr' z)
  rw [← eq]
  simp only [map_sum,map_smul,kill,smul_zero,Finset.sum_const_zero]

def PolynomialTest (J : ι → X →L[ℝ] Y) (p : ι → Stretch) (L : Set ℝ)
    (s : Bool → List ℝ) : Prop :=
  ∃ C : ι → Y →L[ℝ] Y, (∀ i, (C i).toLinearMap.IsSymmetric) ∧
    (∃ i y, C i y ≠ 0) ∧
    (∀ x, load J C x ∈ quiet (Stretch.stiffness J p) (Stretch.test J p) L) ∧
    Test (Stretch.stiffness J p) (Stretch.test J p) L (Stretch.stiffness J p + -load J C) s

theorem polynomial_iff (s : Bool → List ℝ) :
    PolynomialTest J p L s ↔ Feasible J p L (fun b => {a | a ∈ s b}) := by
  constructor
  · rintro ⟨C,hc,ne,sub,q⟩
    exact ⟨C,hc,ne,sub,(test_iff ((Stretch.split J p).symm.add (negative hc)) s).mp q⟩
  · rintro ⟨C,hc,ne,sub,q⟩
    exact ⟨C,hc,ne,sub,(test_iff ((Stretch.split J p).symm.add (negative hc)) s).mpr q⟩

theorem finite_product {B : Bipartite Ω J} (m : MassGram B)
    (ha : ∃ a, 0 < (p a).rest) (hl : h ∈ L) (hn : h ≠ 0) (hp : 0 < τ) (g : grid L τ) :
    ∃ (R : ℝ) (s : Bool → List ℝ),
      (∀ b a, a ∈ s b ↔ a ∈ lattice τ b ∧ a ≤ R) ∧
      (Rival J p L ↔ PolynomialTest J p L s) := by
  classical
  obtain ⟨R,fin,eq⟩ := finite_criterion m ha hl hn hp g
  let s := fun b => (fin b).toFinset.toList
  have hs (b : Bool) (a : ℝ) : a ∈ s b ↔ a ∈ lattice τ b ∩ Iic R := by simp only [s,
    Finset.mem_toList,Set.Finite.mem_toFinset]
  have he : (fun b => {a | a ∈ s b}) = (fun b => lattice τ b ∩ Iic R) :=
    funext fun b => Set.ext (hs b)
  exact ⟨R,s,hs,by rw [polynomial_iff,he,eq]⟩

assert_kernel_only factors
assert_kernel_only root
assert_kernel_only Test
assert_kernel_only test_iff
assert_kernel_only PolynomialTest
assert_kernel_only polynomial_iff
assert_kernel_only finite_product
end Graph
end TetraStereo.Engine.RingSaddle.Passage
end
