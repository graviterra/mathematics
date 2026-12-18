import TetraStereo.Combinatorics.GeoSmallWeights
import TetraStereo.Combinatorics.GeoNineRows

/-!
# Incidence and first moments of the twenty sites

Each identity is checked on one site and then summed over all labels.
In particular an integral congruence retains the contributions of the
directed edge sites with the correct orientation.
-/
namespace Zakharov.Small
open Face Ten Finset
abbrev Q := I → ℤ
abbrev Array21 := Fin 21 → Q
def bary (p : Point) : Q := Fin.cons (3 - ∑ j, p j) p
def corner (i : I) : Q := fun j => if j = i then 3 else 0
def ctr (i : I) : Q := fun j => if j = i then 0 else 1
def edge (i j : I) : Q := fun k => if k = i then 2 else if k = j then 1 else 0

def entry (q : Q) : Weights where
  v i := if q = corner i then 1 else 0
  x i j := if q = edge i j then 1 else 0
  o i := if q = ctr i then 1 else 0

def weights (Y : Array21) : Weights where
  v i := ∑ j, (entry (Y j)).v i
  x i k := ∑ j, (entry (Y j)).x i k
  o i := ∑ j, (entry (Y j)).o i

def moment (W : Weights) (a b c d : I) : ℕ :=
  3*W.v a + 2*W.x a b + W.x b a + 2*W.x a c + W.x c a + W.o d

def identities (q : Q) (a b c d : I) : Prop :=
  let w := entry q
  (w.F a b c d).mass = (if q d = 0 then 1 else 0) ∧
  w.x b a + w.x c a + w.o d = (if q d = 0 ∧ q a = 1 then 1 else 0) ∧
  (moment w a b c d : ℤ) = (if q d = 0 then q a else 0) ∧
  w.charge a b c d + w.charge a b d c + w.charge a c d b + w.charge b c d a =
    2 + (w.v a + w.v b + w.v c + w.v d)

instance (q : Q) (a b c d : I) : Decidable (identities q a b c d) := by
  unfold identities
  dsimp only
  infer_instance

instance (a b c d : I) : Decidable (Distinct a b c d) := by
  unfold Distinct
  infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem single {p : Point} (hp : p ∈ model7) {a b c d : I} (hd : Distinct a b c d) :
    identities (bary p) a b c d := by
  have cert : ∀ a b c d : I, Distinct a b c d →
      model7.all (fun q => decide (identities (bary q) a b c d)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (cert a b c d hd) p hp)

def InChart (Y : Array21) := ∀ i, ∃ p ∈ model7, Y i = bary p
def side (Y : Array21) (d : I) := univ.filter fun i => Y i d = 0
def segment (Y : Array21) (a d : I) := univ.filter fun i => Y i d = 0 ∧ Y i a = 1

theorem count {Y : Array21} (mem : InChart Y) {a b c d : I} (hd : Distinct a b c d) :
    let W := weights Y
    (W.F a b c d).mass = #(side Y d) ∧
    W.x b a + W.x c a + W.o d = #(segment Y a d) ∧
    (moment W a b c d : ℤ) = ∑ i ∈ side Y d, Y i a ∧
    W.charge a b c d + W.charge a b d c + W.charge a c d b + W.charge b c d a =
      42 + (W.v a + W.v b + W.v c + W.v d) := by
  have eq (i : Fin 21) : identities (Y i) a b c d := by
    obtain ⟨p,hp,he⟩ := mem i
    rw [he]
    exact single hp hd
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [weights,Weights.F,Facet.mass,side,sum_add_distrib,sum_boole,Nat.cast_id]
      using sum_congr (s₁:=univ) rfl (fun i _ => (eq i).1)
  · simpa only [weights,segment,sum_add_distrib,sum_boole,Nat.cast_id]
      using sum_congr (s₁:=univ) rfl (fun i _ => (eq i).2.1)
  · simpa only [moment,weights,side,sum_filter,Nat.cast_add,Nat.cast_mul,Nat.cast_sum,
      sum_add_distrib,← mul_sum] using sum_congr (s₁:=univ) rfl (fun i _ => (eq i).2.2.1)
  · simpa only [weights,Weights.charge,Weights.F,Facet.mass,sum_add_distrib,sum_const,
      card_univ,Fintype.card_fin,smul_eq_mul] using
      sum_congr (s₁:=univ) rfl (fun i _ => (eq i).2.2.2)

assert_kernel_only count
end Zakharov.Small
