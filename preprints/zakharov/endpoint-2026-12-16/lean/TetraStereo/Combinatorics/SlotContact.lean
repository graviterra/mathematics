import TetraStereo.Combinatorics.SlotDegree

/-! # A fixed vertex and its partners of the same parity

The carriers of a midpoint are exactly the nonsingleton maximal supports
incident at both endpoints. Distinct partners give distinct midpoints.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {F G H A B : Finset (Fin n)}
  {q r s : Fin 5 → ℤ}
variable {i j k : Fin n} {c : Fin 5 → Fin 2} {S : Finset (Fin n)}

def middle (b : Fin 5 → Row (Fin n)) (i j : Fin n) (l : Fin 5) : ℤ :=
  (b l i + b l j) / 2

theorem middle_eq (hi : i ∈ vertexColor b c) (hj : j ∈ vertexColor b c) (l) :
    b l i + b l j = middle b i j l + middle b i j l := by
  have hp := congrArg Fin.val (congrFun ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) l)
  simp only [parity] at hp
  unfold middle
  omega

theorem middle_comm (b : Fin 5 → Row (Fin n)) (i j : Fin n) :
    middle b i j = middle b j i := by funext l; simp [middle,add_comm]

theorem middle_inj (hu : UnitConfig (fun i j => b j i)) (hi : i ∈ vertexColor b c) :
    Set.InjOn (middle b i) ↑(vertexColor b c) := by
  intro j hj k hk eq
  apply Ten.unit_inj hu
  funext l
  have h := middle_eq hi hj l
  rw [eq] at h
  exact add_left_cancel (h.trans (middle_eq hi hk l).symm)

theorem contact_rep (hu : UnitConfig (fun i j => b j i))
    (hi : i ∈ vertexColor b c) (hj : j ∈ vertexColor b c) (ne : i ≠ j) :
    Represents b ({i} ∪ {j}) (middle b i j) ∧ 1 < (({i} ∪ {j}) : Finset (Fin n)).card :=
  midpoint_support (pair_vertex b i) (pair_vertex b j) ((Ten.unit_inj hu).ne ne) (middle_eq hi hj)

theorem incident_both (hf : Peak b F) (ne : i ≠ j) (sub : ({i} ∪ {j}) ⊆ F) :
    F ∈ incident b i ∩ incident b j := by
  have ij : i ∈ F ∧ j ∈ F := by simpa only [union_subset_iff,singleton_subset_iff] using sub
  have large : 1 < F.card :=
    lt_of_lt_of_le (by simp [ne]) (card_le_card sub)
  exact mem_inter.mpr ⟨mem_incident.mpr ⟨mem_nontrivialPeaks.mpr ⟨hf,large⟩,ij.1⟩,
    mem_incident.mpr ⟨mem_nontrivialPeaks.mpr ⟨hf,large⟩,ij.2⟩⟩

theorem contact (hu : UnitConfig (fun i j => b j i))
    (hi : i ∈ vertexColor b c) (hj : j ∈ vertexColor b c) (ne : i ≠ j) :
    (incident b i ∩ incident b j).Nonempty := by
  obtain ⟨F,hf,sub⟩ := Viable.extend (b:=b) (S:={i} ∪ {j})
    ⟨middle b i j,(contact_rep hu hi hj ne).1⟩
  exact ⟨F,incident_both (mem_peaks.mp hf) ne sub⟩

theorem private_contact (hu : UnitConfig (fun i j => b j i))
    (hi : i ∈ vertexColor b c) (hj : j ∈ vertexColor b c) (ne : i ≠ j)
    (sub : incident b i ∩ incident b j ⊆ {F}) : Site b F (middle b i j) := by
  obtain ⟨G,hg⟩ := contact hu hi hj ne
  have eq := mem_singleton.mp (sub hg)
  subst G
  obtain ⟨rep,big⟩ := contact_rep hu hi hj ne
  refine ⟨(mem_nontrivialPeaks.mp (mem_incident.mp (mem_inter.mp hg).1).1).1,
    {i} ∪ {j},rep,big,?_⟩
  exact fun T ht inc => mem_singleton.mp (sub (incident_both ht ne inc))

theorem paired_contact (hu : UnitConfig (fun i j => b j i))
    (hi : i ∈ vertexColor b c) (hj : j ∈ vertexColor b c) (ne : i ≠ j)
    (fi : i ∈ F) (fj : j ∈ F) (sub : incident b i ∩ incident b j ⊆ {F,G}) :
    Paired b F G (middle b i j) := by
  obtain ⟨rep,big⟩ := contact_rep hu hi hj ne
  refine ⟨{i} ∪ {j},rep,big,union_subset (singleton_subset_iff.mpr fi) (singleton_subset_iff.mpr fj),?_⟩
  intro T ht inc
  simpa using sub (incident_both ht ne inc)

assert_kernel_only middle_inj
assert_kernel_only private_contact
assert_kernel_only paired_contact
end Zakharov.Lattice
