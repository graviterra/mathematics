import TetraStereo.Combinatorics.UniversalMolOrbitRadical

/-! # Which signs can change over a field of measurements?

Each automorphism acts on each radical by a multiplier in {1,−1}.
Assign the identity multiplier to zero. A radical has a variable
sign exactly when its value is outside the base field.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.OrbitRadical
noncomputable section

variable {ι : Type} (K : Subfield ℝ) (r : ι → ℝ)

abbrev Aut := extension K r ≃ₐ[K] extension K r

def flip (g : Aut K r) (i : ι) : ℝ :=
  if g (gen K r i) = gen K r i then 1 else -1

theorem flip_eq (_sq : ∀ i, r i ^ 2 ∈ K) (g : Aut K r) (i : ι) :
    flip K r g i = 1 ∨ flip K r g i = -1 := by
  unfold flip
  split <;> simp

theorem flip_one (_sq : ∀ i, r i ^ 2 ∈ K) (i : ι) : flip K r 1 i = 1 := by
  simp [flip]

theorem flip_zero (_sq : ∀ i, r i ^ 2 ∈ K) (g : Aut K r) (i : ι) (zero : r i = 0) :
    flip K r g i = 1 := by
  have h : gen K r i = 0 := Subtype.ext zero
  simp [flip,h]

private theorem neg_of_moved (sq : ∀ i, r i ^ 2 ∈ K) (g : Aut K r) (i : ι)
    (ne : g (gen K r i) ≠ gen K r i) : g (gen K r i) = -gen K r i := by
  have eq : g (gen K r i)^2 = gen K r i^2 := by
    rw [← map_pow,gen_sq K r sq,g.commutes]
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp eq).resolve_left ne

theorem flip_apply (sq : ∀ i, r i ^ 2 ∈ K) (g : Aut K r) (i : ι) :
    (g (gen K r i) : ℝ) = flip K r g i * r i := by
  unfold flip
  by_cases e : g (gen K r i) = gen K r i
  · rw [if_pos e,e,one_mul]
    rfl
  rw [if_neg e,neg_of_moved K r sq g i e,neg_one_mul]
  rfl

theorem flip_mul (sq : ∀ i, r i ^ 2 ∈ K) (g h : Aut K r) (i : ι) :
    flip K r (g*h) i = flip K r g i * flip K r h i := by
  unfold flip
  change (if g (h (gen K r i)) = gen K r i then (1:ℝ) else -1) = _
  by_cases fix : h (gen K r i) = gen K r i
  · rw [if_pos fix,fix,mul_one]
  have neg := neg_of_moved K r sq h i fix
  rw [if_neg fix,neg,map_neg]
  by_cases keep : g (gen K r i) = gen K r i
  · have ne : -gen K r i ≠ gen K r i := neg ▸ fix
    rw [if_pos keep,keep,if_neg ne,one_mul]
  rw [if_neg keep,neg_of_moved K r sq g i keep,neg_neg,if_pos rfl]
  simp

theorem flip_injective (sq : ∀ i, r i ^ 2 ∈ K) : Function.Injective (flip K r) := by
  intro g h eq
  have same : g.toAlgHom = h.toAlgHom := by
    apply IntermediateField.adjoin_algHom_ext K
    rintro _ ⟨i,rfl⟩
    change g (gen K r i) = h (gen K r i)
    apply Subtype.ext
    exact (flip_apply K r sq g i).trans (by rw [eq,← flip_apply K r sq h i])
  exact AlgEquiv.ext fun x => DFunLike.congr_fun same x

theorem aut_count [Finite ι] (sq : ∀ i, r i ^ 2 ∈ K) :
    Nat.card (Aut K r) = Module.finrank K (extension K r) := by
  letI := finite K r sq
  letI := galois K r sq
  exact IsGalois.card_aut_eq_finrank K (extension K r)

theorem fixed_iff [Finite ι] (sq : ∀ i, r i ^ 2 ∈ K) (x : extension K r) :
    (x:ℝ) ∈ K ↔ ∀ g : Aut K r, g x = x := by
  letI := finite K r sq
  letI := galois K r sq
  rw [← IsGalois.mem_range_algebraMap_iff_fixed]
  refine ⟨fun hx => ⟨⟨x,hx⟩,rfl⟩,?_⟩
  rintro ⟨a,rfl⟩
  exact a.property

theorem flippable [Finite ι] (sq : ∀ i, r i ^ 2 ∈ K) (i : ι) :
    (∃ g : Aut K r, flip K r g i = -1) ↔ r i ∉ K := by
  change _ ↔ ¬ (gen K r i : ℝ) ∈ K
  rw [fixed_iff K r sq,not_forall]
  apply exists_congr
  intro g
  unfold flip
  split <;> simp_all
  norm_num

assert_kernel_only flip_eq
assert_kernel_only flip_one
assert_kernel_only flip_zero
assert_kernel_only flip_apply
assert_kernel_only flip_mul
assert_kernel_only flip_injective
assert_kernel_only aut_count
assert_kernel_only fixed_iff
assert_kernel_only flippable
end
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.OrbitRadical
