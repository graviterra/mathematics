import TetraStereo.Combinatorics.ThreePrivate

/-! # Representations on intersecting maximal supports

A site on F that can also be carried by G is allowed to have other
representations. Which maximal supports contain its representing labels
is independent of the representation.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {F G A B : Finset (Fin n)}
  {q r s : Fin 5 → ℤ}

/-- A marked point represented in F with all carriers among F and G. -/
def Paired (b : Fin 5 → Row (Fin n)) (F G : Finset (Fin n)) (q : Fin 5 → ℤ) : Prop :=
  ∃ A, Represents b A q ∧ 1 < A.card ∧ A ⊆ F ∧
    ∀ T, Peak b T → A ⊆ T → T = F ∨ T = G

/-- If F and G are distinct maximal supports, these are precisely the points whose maximal carriers are F and G. -/
def Shared (b : Fin 5 → Row (Fin n)) (F G : Finset (Fin n)) (q : Fin 5 → ℤ) : Prop :=
  ∃ A, Represents b A q ∧ 1 < A.card ∧ A ⊆ F ∧ A ⊆ G ∧
    ∀ T, Peak b T → A ⊆ T → T = F ∨ T = G

theorem transfer_rep (hf : Peak b F) (ha : Represents b A q) (hb : Represents b B q)
    (af : A ⊆ F) : B ⊆ F := by
  by_contra no
  obtain ⟨z,hz⟩ := hf.1
  obtain ⟨_,_,van,pos,_⟩ := expose hf hz hb hb no no
  exact pos.ne' (expose_value ha af van)

theorem Site.paired (h : Site b F q) (G : Finset (Fin n)) : Paired b F G q := by
  obtain ⟨S,rep,large,uniq⟩ := h.private_support
  obtain ⟨T,mem,inc⟩ := Viable.extend (b:=b) (S:=S) ⟨q,rep⟩
  have e := uniq T (mem_peaks.mp mem) inc
  exact ⟨S,rep,large,e ▸ inc,fun U hU hS => .inl (uniq U hU hS)⟩

theorem Paired.carried (h : Paired b F G q) : Carried b (F ∪ G) q := by
  obtain ⟨S,rep,_,_,uniq⟩ := h
  refine ⟨S,rep,fun T ht inc => ?_⟩
  rcases uniq T ht inc with rfl|rfl
  · exact subset_union_left
  · exact subset_union_right

theorem Shared.left (h : Shared b F G q) : Paired b F G q := by
  obtain ⟨S,rep,large,inc,_,uniq⟩ := h
  exact ⟨S,rep,large,inc,uniq⟩

theorem Shared.symm (h : Shared b F G q) : Shared b G F q := by
  obtain ⟨S,rep,large,inc,inc',uniq⟩ := h
  exact ⟨S,rep,large,inc',inc,fun U ht hS => (uniq U ht hS).symm⟩

theorem Shared.meet (h : Shared b F G q) : ∃ i, i ∈ F ∧ i ∈ G := by
  obtain ⟨A,_,large,af,ag,_⟩ := h
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by omega)
  exact ⟨i,af hi,ag hi⟩

theorem Shared.not_private (h : Shared b F G q) (hg : Peak b G) (ne : F ≠ G) :
    ¬ Site b F q := by
  intro hq
  obtain ⟨A,rep,_,_,ag,_⟩ := h
  obtain ⟨B,other,_,uniq⟩ := hq.private_support
  exact ne (uniq G hg (transfer_rep hg rep other ag)).symm

theorem Paired.cases (h : Paired b F G q) (hf : Peak b F) :
    Site b F q ∨ Shared b F G q := by
  obtain ⟨A,rep,size,af,inc⟩ := h
  by_cases ag : A ⊆ G
  · exact .inr ⟨A,rep,size,af,ag,inc⟩
  exact .inl ⟨hf,A,rep,size,fun T ht sub =>
    (inc T ht sub).resolve_right (fun eq => ag (eq ▸ sub))⟩

assert_kernel_only transfer_rep
assert_kernel_only Shared.not_private
assert_kernel_only Paired.cases
end Zakharov.Lattice
