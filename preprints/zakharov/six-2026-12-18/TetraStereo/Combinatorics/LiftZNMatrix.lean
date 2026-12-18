import TetraStereo.Combinatorics.LiftZNPairs
import TetraStereo.Combinatorics.LiftZNIndex

/-! Check the central digit of each permitted projection against the exact library. -/
namespace Zakharov.Family.LiftZ.Nineteen
open Eight Ten Face

def bundle (k : ℕ) :=
  let v := unpack raw k
  (presence v,factor v)

def testPair (rs : Q × Q) : Bool :=
  let r := rs.1
  let s := rs.2
  let miss := forbidden r sites ||| forbidden s sites ||| forbidden (residual r s) sites
  let y := inverse (tariff r s) sites
  codes.all fun k =>
    let p := bundle k
    (p.1 &&& miss != 0) || hits (fast p.2 y) index

def AcceptedRow (k : ℕ) (r : Q) :=
  r ∈ eligible ∧ presence (unpack raw k) &&& forbidden r sites = 0

set_option maxHeartbeats 2500000 in
theorem read_table (cert : patterns.flatten.all testPair = true) {k : ℕ} (mem : k ∈ codes)
    {r s t : Q} (hr : AcceptedRow k r) (hs : AcceptedRow k s) (ht : AcceptedRow k t)
    (eq : adds r s t) (b : (Eight.chart (unpack raw k) r s).Bounded) :
    (Eight.chart (unpack raw k) r s).Listed := by
  obtain ⟨e,p⟩ := pair_mem hr.1 hs.1 ht.1 eq
  have h := List.all_eq_true.mp cert _ p
  unfold testPair at h
  have hx := List.all_eq_true.mp h _ mem
  simp only [bundle,e,Nat.and_or_distrib_left,hr.2,hs.2,ht.2,Nat.zero_or,
    bne_self_eq_false,Bool.false_or] at hx
  have m := beq_iff_eq.mp (List.all_eq_true.mp weights _ mem)
  rw [fast_eq _ _ _ m (by rfl) b] at hx
  exact ⟨_,sound _ indexed hx,Facet.decode b⟩

assert_kernel_only read_table
end Zakharov.Family.LiftZ.Nineteen
