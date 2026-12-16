import TetraStereo.Combinatorics.CubicIndividual
import TetraStereo.Combinatorics.CubicThreeNormals

/-! # A private class cannot belong to the spans of two other carriers -/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {F G A B : Finset (Fin n)}
  {q r s : Fin 5 → ℤ}

variable {H : Finset (Fin n)}

abbrev ClassSpace (b : Fin 5 → Row (Fin n)) :=
  Quartic5 ⧸ Submodule.span ℚ (Set.range (vertexColumn b))

noncomputable def carrierSpan (b : Fin 5 → Row (Fin n)) (F : Finset (Fin n)) :
    Submodule ℚ (ClassSpace b) :=
  Submodule.span ℚ {x | ∃ y, Site b F y ∧ x = quarticClass b y}

theorem Site.mem_span (hq : Site b F q) : quarticClass b q ∈ carrierSpan b F :=
  Submodule.subset_span (show ∃ y, Site b F y ∧ quarticClass b q = quarticClass b y from
    ⟨q,hq,rfl⟩)

def PrivateLift (b : Fin 5 → Row (Fin n)) (T : ClassSpace b →ₗ[ℚ] Quartic5) : Prop :=
  ∀ {F q}, Site b F q → ∃ c : Fin n → ℚ, (∀ i, i ∉ F → c i = 0) ∧
    T (quarticClass b q) = rationalColumn q + ∑ i, c i • vertexColumn b i

theorem common_lift (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i))
    (hn : 124 ≤ n) : ∃ T, PrivateLift b T := by
  let I := {P : Finset (Fin n) × (Fin 5 → ℤ) // Site b P.1 P.2}
  obtain ⟨T,c,_,off,eq⟩ := private_section (κ:=I) (F:=fun j => j.val.1) (z:=fun j => j.val.2)
    ho hu hn (fun j => j.property)
  refine ⟨T,?_⟩
  intro F q site
  let j : I := ⟨(F,q),site⟩
  exact ⟨c j,off j,eq j⟩

theorem PrivateLift.kill {T : ClassSpace b →ₗ[ℚ] Quartic5} (ht : PrivateLift b T)
    {f : Form5} (van : ∀ i ∈ F, valueAt (fun l => b l i) f = 0)
    {x : ClassSpace b} (mem : x ∈ carrierSpan b F) : f ∈ LinearMap.ker (contract (T x)) := by
  suffices le : carrierSpan b F ≤ LinearMap.ker ((lowerSlot f).comp T) from
    LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp (le mem))
  apply Submodule.span_le.mpr
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨c,off,eq⟩ := ht hy
  rw [SetLike.mem_coe,LinearMap.mem_ker,LinearMap.comp_apply,eq,map_add,lower_column,
    hy.value_zero van,zero_smul,zero_add,map_sum]
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : i ∈ F
  · rw [map_smul,vertexColumn,lower_column,van i hi,zero_smul,smul_zero]
  rw [off i hi,zero_smul,map_zero]

theorem no_three_tags (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i))
    (hn : 124 ≤ n) (hq : Site b F q) (hr : Site b G r) (hs : Site b H s)
    (fg : F ≠ G) (fh : F ≠ H) (gh : G ≠ H)
    (mg : quarticClass b q ∈ carrierSpan b G)
    (mh : quarticClass b q ∈ carrierSpan b H) : False := by
  obtain ⟨T,ht⟩ := common_lift ho hu hn
  obtain ⟨f,g,h,vf,vg,vh,_,_,_,_,_,gq,_,_,_,li⟩ := three_normals hq hr hs fg fh gh
  have kg := ht.kill vg mg
  have big := three_normals_rank li (ht.kill vf hq.mem_span) kg (ht.kill vh mh)
  obtain ⟨c,off,eq⟩ := ht hq
  exact gq.ne' (individual ho hu hq off eq big g (LinearMap.mem_ker.mp kg) none)

assert_kernel_only common_lift
assert_kernel_only PrivateLift.kill
assert_kernel_only no_three_tags
#print axioms Zakharov.Lattice.no_three_tags
end Zakharov.Lattice
