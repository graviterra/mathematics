import TetraStereo.Combinatorics.UniversalConicClassification
import TetraStereo.Combinatorics.UniversalConicEncodeBare

/-! # The isolated scalar spectrum of the three ordered readings alone

A single fixed ring with rational affine bounds at its three registered
sites realizes the entire isolated scalar spectrum of the shared-normal
language. A target of algebraic degree d ≤ 4 needs at most d − 1 free
parameters in this construction. This is an upper bound on the number
of parameters, with no claim of minimality.
-/
namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic
open HexagonStrip FM Filter Encode
open scoped Topology

namespace Triple
variable {n : ℕ}

def bareModel (b : Fin 6 → Dial n) (m : V) (z : Fin n → ℝ) :=
  ∀ i, reads i m (applyDials b z)

def programmed (b : Fin 6 → Dial n) (i : Fin 3) : Sensor n :=
  ⟨(device i).frame,b (i.castAdd 3),b (i.natAdd 3),false⟩

theorem bare_language (b : Fin 6 → Dial n) : Language (bareModel b) := by
  have eq : bareModel b = Registered ((List.finRange 3).map (programmed b)) [] := by
    funext m z
    simp only [bareModel,site_iff,Registered,List.forall_mem_map,List.mem_finRange,true_implies,
      FM.Fits,List.not_mem_nil,false_implies,implies_true,and_true]
    simp only [programmed,Sensor.read,device,Measure.dial_eval,applyDials]
  rw [eq]
  exact registered _ _

def BareAt (a : ℝ) (n : ℕ) :=
  ∃ (b : Fin 6 → Dial n) (d : Dial n) (v : V) (w : Fin n → ℝ),
    (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧ (∀ j, 0 ≤ (b j).atPoint w ∧ (b j).atPoint w ≤ 1) ∧
    d.atPoint w = a ∧ ∀ m z, bareModel b m z ↔ m = v ∧ z = w

def Bare (a : ℝ) := ∃ n : ℕ, n ≤ 3 ∧ BareAt a n

theorem BareAt.isolable {a : ℝ} (h : BareAt a n) : Isolable a := by
  obtain ⟨b,d,v,w,_,_,value,unique⟩ := h
  have p := (unique v w).mpr ⟨rfl,rfl⟩
  have unit := ((site_iff 0 v _).mp (p 0)).2.1
  exact ⟨n,bareModel b,d,bare_language b,⟨Set.univ,univ_mem,fun m z _ q _ => by
    rw [((unique m z).mp q).2,value]⟩,v,unit,w,p,value⟩

theorem bare_degree_spectrum (a : ℝ) :
    (∃ n : ℕ, n ≤ (minpoly ℚ a).natDegree - 1 ∧ BareAt a n) ↔ QuarticOrLess a := by
  constructor
  · rintro ⟨_,_,h⟩
    exact h.isolable.degree
  intro h
  obtain ⟨n,k,p⟩ := Three.bare_degree h.1 h.2
  exact ⟨n,by omega,p⟩

theorem bare_spectrum (a : ℝ) : Bare a ↔ QuarticOrLess a := by
  constructor
  · rintro ⟨_,_,h⟩
    exact h.isolable.degree
  exact fun h => Three.bare h.1 h.2

end Triple

theorem one_ring_bare (a : ℝ) : Isolable a ↔ Triple.Bare a :=
  (isolated_spectrum a).trans (Triple.bare_spectrum a).symm

assert_kernel_only Triple.bare_language
assert_kernel_only Triple.bare_degree_spectrum
assert_kernel_only Triple.bare_spectrum
assert_kernel_only one_ring_bare
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic
