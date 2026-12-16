import TetraStereo.Combinatorics.SlotFlatRank

/-! # Common vertices of two or three distinct peaks

Each peak has a site on its full support when the intersection has at
least two labels. Two or three independent exposing forms therefore
vanish at every common vertex. This gives a rank bound and hence a
cardinality bound without any hypothesis of ambient full dimension.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n : ℕ} {b : Fin 5 → Row (Fin n)} {F G H S : Finset (Fin n)}

abbrev flatCloud (b : Fin 5 → Row (Fin n)) (S : Finset (Fin n)) :
    Configuration ↥S 5 := fun i j => b j i.val

private theorem flat_normal {f : Form5} (hs : S ⊆ F)
    (hf : ∀ i ∈ F, valueAt (fun l => b l i) f = 0) :
    f ∈ LinearMap.ker (flatRead (flatCloud b S)) :=
  LinearMap.mem_ker.mpr (funext fun i => hf i.val (hs i.property))

private theorem site_of_large (hf : Peak b F) (hs : S ⊆ F) (big : 1 < S.card) :
    ∃ q, Site b F q := by
  obtain ⟨q,hq⟩ := hf.1
  exact ⟨q,full_site hf hq (big.trans_le (card_le_card hs))⟩

theorem double_kernel (hf : Peak b F) (hg : Peak b G) (fg : F ≠ G)
    (big : 1 < (F ∩ G).card) :
    2 ≤ Module.finrank ℚ (LinearMap.ker (flatRead (flatCloud b (F ∩ G)))) := by
  obtain ⟨q,hq⟩ := site_of_large hf inter_subset_left big
  obtain ⟨r,hr⟩ := site_of_large hg inter_subset_right big
  obtain ⟨f,mf,fq,fr,_⟩ := cubic_site_normal hq hr hr fg fg
  obtain ⟨g,mg,gr,gq,_⟩ := cubic_site_normal hr hq hq fg.symm fg.symm
  have li : LinearIndependent ℚ ![f,g] := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    rw [Fin.sum_univ_two] at ha
    change a 0 • f + a 1 • g = 0 at ha
    have eq := congrArg (valueAt q) ha
    have er := congrArg (valueAt r) ha
    simp only [map_add,map_smul,map_zero,smul_eq_mul,fq,mul_zero,zero_add] at eq
    simp only [map_add,map_smul,map_zero,smul_eq_mul,gr,mul_zero,add_zero] at er
    fin_cases i
    · exact (mul_eq_zero.mp er).resolve_right fr.ne'
    · exact (mul_eq_zero.mp eq).resolve_right gq.ne'
  let K := LinearMap.ker (flatRead (flatCloud b (F ∩ G)))
  have fk : f ∈ K := flat_normal inter_subset_left mf
  have gk : g ∈ K := flat_normal inter_subset_right mg
  let v (i : Fin 2) : K := ⟨![f,g] i,by fin_cases i <;> assumption⟩
  have lk : LinearIndependent ℚ v := LinearIndependent.of_comp K.subtype li
  simpa using lk.fintype_card_le_finrank

theorem triple_kernel (hf : Peak b F) (hg : Peak b G) (hh : Peak b H)
    (fg : F ≠ G) (fh : F ≠ H) (gh : G ≠ H) (big : 1 < (F ∩ G ∩ H).card) :
    3 ≤ Module.finrank ℚ (LinearMap.ker (flatRead (flatCloud b (F ∩ G ∩ H)))) := by
  have sf : F ∩ G ∩ H ⊆ F := inter_subset_left.trans inter_subset_left
  have sg : F ∩ G ∩ H ⊆ G := inter_subset_left.trans inter_subset_right
  obtain ⟨q,hq⟩ := site_of_large hf sf big
  obtain ⟨r,hr⟩ := site_of_large hg sg big
  obtain ⟨s,hs⟩ := site_of_large hh inter_subset_right big
  obtain ⟨f,g,h,mf,mg,mh,_,_,_,_,_,_,_,_,_,li⟩ := three_normals hq hr hs fg fh gh
  exact three_normals_rank li (flat_normal sf mf) (flat_normal sg mg)
    (flat_normal inter_subset_right mh)

theorem double_cap (hu : UnitConfig (fun i j => b j i)) (hf : Peak b F) (hg : Peak b G)
    (fg : F ≠ G) : (F ∩ G).card ≤ 11 := by
  by_cases big : 1 < (F ∩ G).card
  · have dim := double_kernel hf hg fg big
    have h := flat_cap (d:=3) (flatCloud b (F ∩ G))
      (unit_reindex hu (Function.Embedding.subtype (· ∈ F ∩ G))) (by omega)
    rw [Fintype.card_coe] at h
    refine h.trans ?_
    unfold Tests
    rw [Sym.card_sym_eq_choose,Fintype.card_option,Fintype.card_fin]
    decide
  omega

theorem triple_cap (hu : UnitConfig (fun i j => b j i)) (hf : Peak b F) (hg : Peak b G)
    (hh : Peak b H) (fg : F ≠ G) (fh : F ≠ H) (gh : G ≠ H) : (F ∩ G ∩ H).card ≤ 4 := by
  by_cases big : 1 < (F ∩ G ∩ H).card
  · have dim := triple_kernel hf hg hh fg fh gh big
    have h := flat_cap (d:=2) (flatCloud b (F ∩ G ∩ H))
      (unit_reindex hu (Function.Embedding.subtype (· ∈ F ∩ G ∩ H))) (by omega)
    rw [Fintype.card_coe] at h
    refine h.trans ?_
    unfold Tests
    rw [Sym.card_sym_eq_choose,Fintype.card_option,Fintype.card_fin]
    decide
  omega

assert_kernel_only double_kernel
assert_kernel_only triple_kernel
assert_kernel_only double_cap
assert_kernel_only triple_cap
#print axioms Zakharov.Lattice.double_cap
#print axioms Zakharov.Lattice.triple_cap
end Zakharov.Lattice
