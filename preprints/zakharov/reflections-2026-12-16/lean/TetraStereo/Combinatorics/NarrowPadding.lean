import TetraStereo.Combinatorics.NarrowLocal
import TetraStereo.Combinatorics.SlotCapPrime
import TetraStereo.Combinatorics.TwoOutside
import TetraStereo.Combinatorics.TwoExposeSite
import TetraStereo.Combinatorics.TwoPrime

/-! # A zero coordinate preserves private sites and protected labels

Embed the four-dimensional array in the first-coordinate-zero flat.
The private-site geometry and integral separating forms in dimension
five restrict to this copy without any loss of information.
-/
namespace Zakharov.Lattice.Narrow
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 4 → Row (Fin n)} {F G A : Finset (Fin n)}
  {q r : Fin 4 → ℤ}

def pad {R : Type} [Zero R] (x : Fin 4 → R) : Fin 5 → R := Fin.cons 0 x

def rows (b : Fin 4 → Row (Fin n)) (l : Fin 5) (i : Fin n) := pad (fun j => b j i) l

abbrev point (p : ℕ) (q : Fin 4 → ℤ) : Space p 4 := fun j => (q j : ZMod p)
abbrev cloud (p : ℕ) (b : Fin 4 → Row (Fin n)) := reduce p (fun i j => b j i)

theorem pad_point (p : ℕ) (q : Fin 4 → ℤ) :
    pad (point p q) = Lattice.point p (pad q) := by
  funext j
  cases j using Fin.cases <;> simp [pad,point,Lattice.point]

theorem pad_cloud (p : ℕ) (b : Fin 4 → Row (Fin n)) (i) :
    pad (cloud p b i) = Lattice.cloud p (rows b) i := pad_point p (fun j => b j i)

theorem pad_unit (hu : UnitConfig (fun i j => b j i)) :
    UnitConfig (fun i j => rows b j i) := by
  intro w hw
  apply hu w
  intro j
  simpa [rows,pad] using hw j.succ

theorem lift_rep (h : Represents b F q) : Represents (rows b) F (pad q) := by
  obtain ⟨θ,nn,mem,mass,eq⟩ := h
  refine ⟨θ,nn,mem,mass,?_⟩
  intro j
  cases j using Fin.cases <;> simp [rows,pad,eq]

theorem lift_viable : Viable (rows b) F ↔ Viable b F := by
  constructor
  · rintro ⟨q,θ,nn,mem,mass,eq⟩
    exact ⟨fun j => q j.succ,θ,nn,mem,mass,fun j => by simpa [rows,pad] using eq j.succ⟩
  rintro ⟨q,h⟩
  exact ⟨_,lift_rep h⟩

theorem lift_peak : Peak (rows b) F ↔ Peak b F := by
  simp only [Peak,lift_viable]

structure Site (b : Fin 4 → Row (Fin n)) (F : Finset (Fin n)) (q : Fin 4 → ℤ) : Prop where
  peak : Peak b F
  private_support : ∃ A, Represents b A q ∧ 1 < A.card ∧
    ∀ T, Peak b T → A ⊆ T → T = F

theorem full_site (hf : Peak b F) (hq : Represents b F q) (hs : 1 < F.card) :
    Site b F q :=
  ⟨hf,F,hq,hs,fun T ht h => hf.2 T h ht.1⟩

theorem Site.lifted (h : Site b F q) : Lattice.Site (rows b) F (pad q) := by
  obtain ⟨S,rep,large,uniq⟩ := h.private_support
  exact ⟨lift_peak.mpr h.peak,S,lift_rep rep,large,fun T ht => uniq T (lift_peak.mp ht)⟩

theorem Site.eventual (h : Site b F q) (hu : UnitConfig (fun i j => b j i)) :
    ∃ M, ∀ p ≥ M, ∀ i, cloud p b i ≠ point p q := by
  obtain ⟨M,hm⟩ := h.lifted.eventual (pad_unit hu)
  refine ⟨M,fun p hp i e => hm p hp i ?_⟩
  rw [← pad_cloud,← pad_point,e]

def pairCloud (v : Fin n → Space p 4) (a d : Space p 4) (i : Option (Option (Fin n))) :=
  i.elim a (SlotCap.extend v d)

theorem pair_safe [Fact p.Prime] (hq : Site b F q) (hr : Site b G r)
    (hv : Hollow p (cloud p b)) {i : Fin n} (hi : i ∉ F ∪ G) :
    Safe4 (pairCloud (cloud p b) (point p q) (point p r)) (some (some i)) := by
  have sum_pad {α : Type} (x : α → Space p 4) (X : α → Space p 5)
      (matchX : ∀ i, pad (x i) = X i) (f : Fin p → α) :
      (∑ j, x (f j) = 0) ↔ (∑ j, X (f j) = 0) := by
    constructor
    · intro e
      funext l
      cases l using Fin.cases with
      | zero => simp [← matchX,sum_apply,pad]
      | succ k => simpa [← matchX,sum_apply,pad] using congrFun e k
    · intro e
      funext k
      simpa [← matchX,sum_apply,pad] using congrFun e k.succ
  have high : Hollow p (Lattice.cloud p (rows b)) := fun f e =>
    hv f ((sum_pad _ _ (pad_cloud p b) f).mpr e)
  intro f e
  refine Lattice.pair_safe hq.lifted hr.lifted high hi f ((sum_pad _ _ ?_ f).mp e)
  intro j
  rcases j with _|(_|i)
  · exact pad_point p q
  · exact pad_point p r
  · exact pad_cloud p b i

theorem restrict_form {f : Space p 5 → ZMod p}
    (aff : ∃ a : ZMod p, ∃ u : Space p 5, ∀ x, f x = a + ∑ j, u j * x j) :
    ∃ a : ZMod p, ∃ u : Space p 4, ∀ x, f (pad x) = a + ∑ j, u j * x j := by
  obtain ⟨a,u,ha⟩ := aff
  exact ⟨a,fun j => u j.succ,fun x => by simp [ha,pad,Fin.sum_univ_succ]⟩

assert_kernel_only Site.lifted
assert_kernel_only Site.eventual
assert_kernel_only pair_safe
assert_kernel_only restrict_form
#print axioms Zakharov.Lattice.Narrow.pair_safe
end Zakharov.Lattice.Narrow
