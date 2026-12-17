import TetraStereo.Combinatorics.TernaryColors

/-! # Reserve one ternary class for every carrier with only one private point -/
namespace Zakharov.Lattice.Ternary
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n : ℕ} {b : Fin 5 → Row (Fin n)} {F A B : Finset (Fin n)}
  {x y z w : Pt} {s : Finset (Fin n)}
variable {U : Finset (Finset (Fin n))} {q : ↥U → Pt} {p : ↥s → ↥s} {a : ↥s → Pt}
  {G : Finset (Fin n)}

def Lone (b : Fin 5 → Row (Fin n)) (F : Finset (Fin n)) (x : Pt) : Prop :=
  Site b F x ∧ ∀ y, Site b F y → y = x

theorem Lone.isolated (hx : Lone b F x) (ha : Represents b A y)
    (e : point 3 y = point 3 x) : y = x := by
  obtain ⟨D,hD,_⟩ := hx.1.private_support
  have eq := (ternary_reflection hx.1 hx.2 ha hD (by rw [e,turn3_self])).2.2
  exact funext fun l => by have := eq l; omega

theorem Lone.only (hx : Lone b F x) (ha : Represents b A x)
    (hg : Peak b G) (sub : A ⊆ G) : G = F := by
  obtain ⟨D,hD,_,only⟩ := hx.1.private_support
  exact only _ hg (transfer_rep hg ha hD sub)

theorem Lone.separate (hx : Lone b F x) (hu : UnitConfig (vertex b)) (gy : Eligible b s y) :
    point 3 y ≠ point 3 x := by
  intro e
  obtain ⟨A,ha⟩ := gy.1.rep
  obtain ⟨i,_,par⟩ := gy.2
  rw [hx.isolated ha e] at par
  obtain ⟨D,hD,_,only⟩ := hx.1.private_support
  have ne := (hx.1.distinct hu i).symm
  obtain ⟨r,eq,rep,large⟩ := parity_midpoint hD (pair_vertex b i) ne par
  have st : Site b F r := ⟨hx.1.peak,_,rep,large,fun T ht sub =>
    only T ht (subset_union_left.trans sub)⟩
  have er := hx.2 r st
  apply ne
  funext k
  have := eq k
  rw [er] at this
  omega

abbrev owner (a : ↥s → Pt) (q : ↥U → Pt) : ↥s ⊕ ↥U → Pt := Sum.elim a q

abbrev key (a : ↥s → Pt) (q : ↥U → Pt) (i : ↥s ⊕ ↥U) := point 3 (owner a q i)

theorem key_inj (hu : UnitConfig (vertex b))
    (ha : Assigned (chosen b s) (Eligible b s) (through b) p a)
    (hq : ∀ i, Lone b i.val (q i)) : Function.Injective (key a q) := by
  rintro (i|i) (j|j) e
  · exact congrArg Sum.inl (ha.1 e)
  · exact ((hq j).separate hu (ha.2 i).1 e).elim
  · exact ((hq i).separate hu (ha.2 j).1 e.symm).elim
  · obtain ⟨A,hA,_,sub,_⟩ := (hq i).1.source
    have eq := (hq j).isolated hA e
    exact congrArg Sum.inr (Subtype.ext ((hq j).only (eq ▸ hA) (hq i).1.peak sub))

assert_kernel_only Lone.isolated
assert_kernel_only Lone.only
assert_kernel_only Lone.separate
assert_kernel_only key_inj
end Zakharov.Lattice.Ternary
