import TetraStereo.Combinatorics.SlotRank

/-! # A support through a vertex has at most two distinct neighbouring contacts

If three further supports through the vertex each contain just their own
partner among three chosen partners, the four normals are independent.
Indeed the first vanishes on all three partners while the others have
a zero diagonal and positive off-diagonal entries.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {F G H A B : Finset (Fin n)}
  {q r s : Fin 5 → ℤ}
variable {i j k : Fin n} {c : Fin 5 → Fin 2} {S : Finset (Fin n)}
variable {f : Finset (Fin n) → Form5} {T : ClassSpace b →ₗ[ℚ] Quartic5}
open Module


theorem fan_impossible {l : Fin n}
    (rules : NormalRules b f)
    (pos : ∀ F ∈ nontrivialPeaks b, ∀ i, 0 ≤ valueAt (fun t => b t i) (f F))
    (low : normalRank f (incident b i) ≤ 3)
    (mf : F ∈ incident b i) (mg : G ∈ incident b i) (mh : H ∈ incident b i)
    (ma : A ∈ incident b i) (fg : F ≠ G) (fh : F ≠ H)
    (fj : j ∈ F) (fk : k ∈ F) (fl : l ∈ F)
    (gj : j ∈ G) (gk : k ∉ G) (gl : l ∉ G)
    (hj : j ∉ H) (hk : k ∈ H) (hl : l ∉ H)
    (aj : j ∉ A) (ak : k ∉ A) (al : l ∈ A) : False := by
  have cf := incident_sub b i mf
  have cg := incident_sub b i mg
  have ch := incident_sub b i mh
  have ca := incident_sub b i ma
  have gh : G ≠ H := fun eq => hj (eq ▸ gj)
  let v : Fin 3 → Form5 := ![f F, f G, f H]
  have ind : LinearIndependent ℚ v := rules.ind F cf G cg H ch fg fh gh
  have span : Submodule.span ℚ (Set.range v) = normalSpan f (incident b i) := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨u,rfl⟩
      fin_cases u
      · exact normalSpan_mem f mf
      · exact normalSpan_mem f mg
      · exact normalSpan_mem f mh
    · rw [finrank_span_eq_card ind,Fintype.card_fin]
      exact low
  have mem : f A ∈ Submodule.span ℚ (Set.range v) := span.symm ▸ normalSpan_mem f ma
  obtain ⟨w,hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp mem
  rw [Fin.sum_univ_three] at hw
  change w 0 • f F + w 1 • f G + w 2 • f H = f A at hw
  have positive {U : Finset (Fin n)} {x : Fin n} (u : U ∈ nontrivialPeaks b) (h : x ∉ U) :
      0 < valueAt (fun t => b t x) (f U) :=
    (pos U u x).lt_of_ne (Ne.symm (mt (rules.van U u x).mp h))
  have ej := congrArg (valueAt (fun t => b t j)) hw
  have ek := congrArg (valueAt (fun t => b t k)) hw
  have el := congrArg (valueAt (fun t => b t l)) hw
  simp only [map_add,map_smul,smul_eq_mul,(rules.van F cf j).mpr fj,
    (rules.van G cg j).mpr gj,mul_zero,zero_add] at ej
  simp only [map_add,map_smul,smul_eq_mul,(rules.van F cf k).mpr fk,
    (rules.van H ch k).mpr hk,mul_zero,zero_add,add_zero] at ek
  simp only [map_add,map_smul,smul_eq_mul,(rules.van F cf l).mpr fl,
    (rules.van A ca l).mpr al,mul_zero,zero_add] at el
  have wp : 0 < w 2 := pos_of_mul_pos_left (ej.symm ▸ positive ca aj) (positive ch hj).le
  have wq : 0 < w 1 := pos_of_mul_pos_left (ek.symm ▸ positive ca ak) (positive cg gk).le
  exact (add_pos (mul_pos wq (positive cg gl)) (mul_pos wp (positive ch hl))).ne' el

assert_kernel_only fan_impossible
#print axioms Zakharov.Lattice.fan_impossible
end Zakharov.Lattice
