import TetraStereo.Combinatorics.PitJoint
import TetraStereo.Combinatorics.PitTrial

/-! Every coordinate in a full projection satisfies the scalar screen. -/
namespace Zakharov.Family.Pit
open Ten ModelFilter LiftZ

def Touch (Y : Data) := ∀ k : Fin 3, ∃ i, Y i 2 = 0 ∧ axis k (Y i) = 0

theorem meets {Y : Data} (mem : ∀ i, Y i ∈ model9) (h : CutRules Y) (touch : Touch Y)
    {r : Q} (ok : ∀ i, good (shift r) (Y i)) (k : Fin 3) : test r k := by
  have e := Track.extreme (each mem h k).1
  have ground : 0 < pop Y k 0 2 ∨ 0 < pop Y k 0 3 ∨ 0 < pop Y k 0 4 := by
    simp only [Track.tail,view] at e
    omega
  have high : 0 < pop Y k 0 3 ∨ 0 < pop Y k 0 4 ∨ 0 < pop Y k 1 2 := e.2
  simp only [test,scan,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq]
  refine ⟨⟨?_,?_⟩,?_⟩
  · obtain ⟨i,hi⟩ := touch k
    exact ⟨_,mem i,hi,ok i⟩
  · rcases ground with g|g|g <;>
      obtain ⟨i,a,b⟩ := positive g <;> exact ⟨_,mem i,⟨a,by omega⟩,ok i⟩
  · rcases high with g|g|g <;>
      obtain ⟨i,a,b⟩ := positive g <;> exact ⟨_,mem i,by omega,ok i⟩

theorem screen {Y : Data} (mem : ∀ i, Y i ∈ model9) (h : CutRules Y) (touch : Touch Y)
    {r : Q} (a : 0 ≤ r.1 ∧ r.1 ≤ 3) (b : 0 ≤ r.2.1 ∧ r.2.1 ≤ 3)
    (c : 0 ≤ r.2.2.1 ∧ r.2.2.1 ≤ 3) (d : 0 ≤ r.2.2.2 ∧ r.2.2.2 ≤ 3)
    (ok : ∀ i, good (shift r) (Y i))
    (vary : ¬ ∀ i, eval (shift r) (Y i) = eval (shift r) (Y 0)) : r ∈ choices := by
  have ne : ¬ (r.1 = r.2.1 ∧ r.1 = r.2.2.1 ∧ r.1 = r.2.2.2) := by
    rintro ⟨u,v,w⟩
    apply vary
    intro i
    simp [eval,shift,← u,← v,← w]
  have t := screened ⟨r.1.toNat,by omega⟩ ⟨r.2.1.toNat,by omega⟩
    ⟨r.2.2.1.toNat,by omega⟩ ⟨r.2.2.2.toNat,by omega⟩
  simp only [Int.toNat_of_nonneg a.1,Int.toNat_of_nonneg b.1,Int.toNat_of_nonneg c.1,
    Int.toNat_of_nonneg d.1,Prod.mk.eta] at t
  apply t
  simp only [admissible,meets mem h touch ok,Bool.and_true,Bool.not_eq_true',
    Bool.and_eq_false_imp,Bool.and_eq_true,beq_iff_eq,beq_eq_false_iff_ne]
  grind

assert_kernel_only screen
end Zakharov.Family.Pit
