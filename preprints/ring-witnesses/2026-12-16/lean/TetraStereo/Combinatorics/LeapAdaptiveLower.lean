import TetraStereo.Combinatorics.LeapAdaptiveTree

/-!
# Lower bounds even if every new site may depend on all earlier answers

Follow the zero-answer path. A candidate period survives whenever a residue
class has been queried no more often than the allowed number of errors.
The hidden block with a single one on that class certifies survival.
-/
namespace TetraStereo.Combinatorics.Universal.Recover.Adaptive
open Tree Finset

def zeroGuess : Tree → ℕ
  | leaf p => p
  | ask _ a _ => zeroGuess a

def hits (p r : ℕ) : Tree → ℕ
  | leaf _ => 0
  | ask i a _ => hits p r a + if i % p = r then 1 else 0

theorem hits_le {p : ℕ} (hp : 0 < p) (t : Tree) :
    ∑ r ∈ range p, hits p r t ≤ depth t := by
  induction t with
  | leaf => simp [hits,depth]
  | ask i a b ih _ =>
    simp only [hits,depth,sum_add_distrib]
    have m := Nat.mod_lt i hp
    rw [sum_ite_eq, if_pos (mem_range.mpr m)]
    omega

theorem sparse {p e : ℕ} (hp : 0 < p) {t : Tree} (lt : depth t < p * (e+1)) :
    ∃ r < p, hits p r t ≤ e := by
  by_contra! no
  have h : ∑ _r ∈ range p, (e+1) ≤ ∑ r ∈ range p, hits p r t :=
    sum_le_sum fun r hr => no r (mem_range.mp hr)
  exact lt.not_ge (by simpa using h.trans (hits_le hp t))

def treeSpike (p r : ℕ) := List.ofFn (fun i : Fin p => decide (i.val = r))

theorem spike_signal {p r i : ℕ} (hp : 0 < p) :
    signal p (treeSpike p r) i = decide (i % p = r) := by
  have h : i % p < (treeSpike p r).length := by simpa [treeSpike] using Nat.mod_lt i hp
  rw [signal,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
  simp [treeSpike]

theorem zero_path {p : ℕ} (hp : 0 < p) (r : ℕ) (t : Tree) :
    Path (signal p (treeSpike p r)) t (hits p r t) (zeroGuess t) := by
  induction t with
  | leaf => exact .done _
  | ask i a b ih _ =>
    simpa only [hits,zeroGuess,spike_signal hp,decide_eq_true_eq] using
      (Path.no (i := i) (b := b) ih)

def CorrectFor (t : Tree) (e p : ℕ) : Prop :=
  ∀ v : List Bool, v.length = p → true ∈ v → false ∈ v →
    ∀ k q, Path (signal p v) t k q → k ≤ e → q = p

theorem force_zero {t : Tree} {p e : ℕ} (hp : 1 < p) (ok : CorrectFor t e p)
    (lt : depth t < p * (e+1)) : zeroGuess t = p := by
  obtain ⟨r,hr,l⟩ := sparse (by omega : 0 < p) lt
  apply ok (treeSpike p r) (by simp [treeSpike]) _ _ _ _ (zero_path (by omega) r t) l
  · exact List.mem_ofFn.mpr ⟨⟨r,hr⟩,by simp⟩
  · by_cases z : r = 0
    · exact List.mem_ofFn.mpr ⟨⟨1,hp⟩,by simp [z]⟩
    · exact List.mem_ofFn.mpr ⟨⟨0,by omega⟩,by simp [Ne.symm z]⟩

theorem tree_lower {t : Tree} {p q e : ℕ} (hp : 1 < p) (pq : p < q)
    (cp : CorrectFor t e p) (cq : CorrectFor t e q) :
    p * (e+1) ≤ depth t := by
  by_contra! lt
  have h := force_zero hp cp lt
  have k := force_zero (hp.trans pq) cq
    (lt.trans_le (Nat.mul_le_mul_right _ pq.le))
  exact pq.ne (h.symm.trans k)

theorem lower_210 {t : Tree} {e : ℕ} (h : solves t e) : 5 * (e+1) ≤ depth t :=
  tree_lower (p := 5) (q := 7) (by decide) (by decide) (h 5 (by simp)) (h 7 (by simp))

assert_kernel_only tree_lower
assert_kernel_only lower_210
end TetraStereo.Combinatorics.Universal.Recover.Adaptive
