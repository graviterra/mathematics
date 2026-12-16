import TetraStereo.Combinatorics.ShortDescentTwenty
import TetraStereo.Combinatorics.ShortDescentCounts
import TetraStereo.Combinatorics.ShortTransportResult

/-!
# The remaining alternatives at the first possible missing size

An actual shortfall would give a local array with no four independent
global prime directions. Every choice of three such directions leads
to four incomparable forced supports with a nonprime cross-ratio.
The statement permits arrays without three directions.
-/
namespace Zakharov.Transport
open ShortDimension Finset
variable {m p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K] [Finite K]

theorem PrimeRows.chart {X : Fin m → Fin 5 → K}
    {A : Matrix (Fin (3+1)) (Fin m) (ZMod p)} (ha : PrimeRows X A) :
    ∃ Y : Fin m → Fin 2 → K, LinearMap.range (ev X) ≤
      LinearMap.range (ev (Plane.point (fun i j => A j.succ i) Y)) := by
  classical
  letI := Fintype.ofFinite K
  let b := fun j : Fin 3 => fun i => algebraMap (ZMod p) K (A j.succ i)
  obtain ⟨Y,hY⟩ := Family.many_fields (d:=3) (e:=2) X b (fun k => ha.2.2 k.succ)
    (fun c a he => by
      have zero := Fintype.linearIndependent_iff.mp ha.independent (Fin.cons c a) (by
        funext i
        simpa [b,Fin.sum_univ_succ,Matrix.row,ha.1,sum_apply] using he i)
      exact ⟨zero 0,fun j => zero j.succ⟩)
  refine ⟨fun i j => Y j i,?_⟩
  rintro r ⟨⟨u,v⟩,hu⟩
  obtain ⟨t,c,a,eq⟩ := hY r ⟨u,v,fun i => congrFun hu.symm i⟩
  refine ⟨(c,Fin.append a t),?_⟩
  funext i
  change c + ∑ j : Fin (3+2), _ = r i
  rw [Fin.sum_univ_add,eq]
  simp only [Plane.point,Fin.append_left,Fin.append_right,b]
  ac_rfl

def Barrier (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] (X : Fin m → Fin 5 → K) : Prop :=
  (¬ ∃ A : Matrix (Fin (4+1)) (Fin m) (ZMod p), PrimeRows X A) ∧
  ∀ A : Matrix (Fin (3+1)) (Fin m) (ZMod p), PrimeRows X A →
    ∃ Y : Fin m → Fin 2 → K,
      Readout p (Plane.point (fun i j => A j.succ i) Y) ∧
      Plane.Obstruction (fun i j => A j.succ i) Y

theorem barrier (hp : 3 * 2 ^ m < p) {X : Fin m → Fin 5 → K}
    (h : Readout p X) (gap : weak p 5 < m) : Barrier p X := by
  constructor
  · rintro ⟨A,ha⟩
    obtain ⟨Y,hY⟩ := global_of_frame (by rw [Fintype.card_fin]; omega) h ha
    exact gap.not_ge ((global_max K).mp ⟨Y,hY⟩)
  · intro A ha
    obtain ⟨Y,le⟩ := ha.chart
    have hy := h.enlarge le
    exact ⟨Y,hy,Plane.above_weak hp hy gap⟩

def Candidate (p m : ℕ) [Fact p.Prime] : Prop :=
  ∃ X : Fin m → Fin 5 → extension p 106, Readout p X ∧ Barrier p X ∧
    ∃ u : Fin 106 → extension p 106, Entries X u

theorem exact_test (hp : threshold 106 < p) :
    weak p 5 ≠ L 5 ↔ weak p 5 < 53 ∧ Candidate p (weak p 5 + 1) := by
  rw [(upper_106 Fact.out hp).lt_iff_ne.symm,local_shortfall hp]
  refine and_congr_right fun hi => ?_
  have size : 3 * 2 ^ (weak p 5 + 1) < p := by
    apply lt_of_le_of_lt _ (parts hp).1
    have le : 3 * 2 ^ (weak p 5 + 1) ≤ 3 * (2:ℕ)^53 :=
      Nat.mul_le_mul_left _ (Last.power (by omega))
    exact le.trans ((by decide +kernel : 3 * (2:ℕ)^53 ≤ 2^55).trans
      (Last.power (by decide)))
  exact ⟨fun ⟨X,h,e⟩ => ⟨X,h,barrier size h (Nat.lt_succ_self _),e⟩,
    fun ⟨X,h,_,e⟩ => ⟨X,h,e⟩⟩

/-- A sufficient condition with no reference to the lattice maximum.
The antecedent still requires the geometric exclusion. -/
theorem exact_of_exclusion (hp : threshold 106 < p)
    (exclude : ∀ m, 42 < m → 2 * L 4 < m → m ≤ 53 → weak p 5 < m →
      ¬ Candidate p m) : weak p 5 = L 5 := by
  by_contra ne
  obtain ⟨hi,c⟩ := (exact_test hp).mp ne
  have low := Last.five_lower (parts hp).1
  exact exclude _ (by omega) (by omega) (by omega) (Nat.lt_succ_self _) c

assert_kernel_only PrimeRows.chart
assert_kernel_only barrier
assert_kernel_only exact_test
assert_kernel_only exact_of_exclusion
#print axioms Zakharov.Transport.barrier
#print axioms Zakharov.Transport.exact_test
#print axioms Zakharov.Transport.exact_of_exclusion
end Zakharov.Transport
