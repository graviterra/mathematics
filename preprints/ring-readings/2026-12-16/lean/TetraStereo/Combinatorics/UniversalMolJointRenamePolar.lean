import TetraStereo.Combinatorics.UniversalMolJointRenameSignal
import TetraStereo.Combinatorics.UniversalMolJointSquareFoldWidth

/-!
# Cancellation at the two real square roots of unity

The last pair of indices runs through an even block. At either base
the same weights therefore occur for (o,i) and (i,o). Alternation
cancels the entire determinant part of the actual polynomial.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename.Sweep.Polar
open HexagonStrip HexagonCage Source.Four Source.Four.Fold

private abbrev pairs := (List.finRange 4).product (List.finRange 4)

private theorem pairs_eq : pairs =
    [(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3),
     (2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3)] := by decide

private theorem append {J : Type} (t : ℝ) (v : J → ℝ) (a b : List J) :
    read t v (a ++ b) = read t v a + t^a.length * read t v b := by
  induction a with
  | nil => simp [read]
  | cons j a ih =>
    simp only [List.cons_append,read,ih,List.length_cons,pow_succ]
    ring

private theorem blocks {J : Type} (t : ℝ) (h : t^2 = 1)
    (v : J → ℝ) (f : Pair 4 × Pair 4 → J) (a : List (Pair 4)) :
    read t v ((a.product pairs).map f) =
      (a.map fun x => read t v (pairs.map fun y => f (x,y))).sum := by
  induction a with
  | nil => simp [List.product,read]
  | cons x a ih =>
    have e : t^pairs.length = 1 := by
      rw [show pairs.length = 2 * 8 by decide,pow_mul,h,one_pow]
    rw [show (x::a).product pairs = pairs.map (Prod.mk x) ++ a.product pairs from rfl,
      List.map_append,append,List.length_map,List.length_map,e,one_mul,ih,
      List.map_cons,List.sum_cons,List.map_map]
    rfl

private theorem cancel (w : Pair 4 → ℝ) (anti : ∀ i j, w (i,j) + w (j,i) = 0) :
    (pairs.map w).sum = 0 := by
  rw [pairs_eq]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  linarith only [anti 0 0,anti 1 1,anti 2 2,anti 3 3,anti 0 1,
    anti 0 2,anti 0 3,anti 1 2,anti 1 3,anti 2 3]

private theorem alternating (p : Map4) (o i j k : Site) :
    volumeAt o p i j k + volumeAt i p o j k = 0 := by
  simp only [volumeAt,det,PiLp.sub_apply]
  ring

theorem distance_only (p : Map4) (t : ℝ) (h : t^2 = 1) :
    curve t p = read t (values p) (pairs.map Sum.inl) := by
  have zero : read t (values p) ((pairs.product pairs).map Sum.inr) = 0 := by
    rw [blocks t h]
    apply cancel
    intro o i
    suffices ∀ a : List (Pair 4),
        read t (values p) (a.map fun y => Sum.inr ((o,i),y)) +
        read t (values p) (a.map fun y => Sum.inr ((i,o),y)) = 0 from this pairs
    intro a
    induction a with
    | nil => simp [read]
    | cons a as ih =>
      rcases a with ⟨j,k⟩
      simp only [List.map_cons,read,values]
      linear_combination alternating p o i j k + t * ih
  unfold curve labels
  rw [append,zero,mul_zero,add_zero]

variable {p : Map4}

theorem raw (hp : UnitEdges p) :
    curve 1 p = 8 + 2 * (Source.Four.A p + B p) ∧
    curve (-1) p = 2 * (Source.Four.A p - B p) := by
  obtain ⟨a,b,c,d⟩ := hp
  rw [distance_only p 1 (by norm_num),distance_only p (-1) (by norm_num),pairs_eq]
  simp only [List.map_cons,List.map_nil,read,values,Source.Four.A,B,
    sub_self,norm_zero,norm_sub_rev (p 1) (p 0),norm_sub_rev (p 2) (p 0),
    norm_sub_rev (p 3) (p 0),norm_sub_rev (p 2) (p 1),norm_sub_rev (p 3) (p 1),
    norm_sub_rev (p 3) (p 2),a,b,c,d]
  constructor <;> ring

theorem permuted_edges (hp : UnitEdges p) {g : Site → Site} (hg : g ∈ ringGroup.moves) :
    UnitEdges (p ∘ g) := by
  obtain ⟨f,k,rfl⟩ := (mem_cycles _).mp hg
  have h : UnitEdges (p ∘ turn false k) := by
    fin_cases k
    · exact hp
    · exact hp.rotate
    · exact hp.rotate.rotate
    · exact hp.rotate.rotate.rotate
  cases f
  · exact h
  rw [show turn true k = turn false k ∘ swap13 from (compose false true k 0).trans
    (by simp [turn]) |>.symm,← Function.comp_assoc]
  exact h.swap

assert_kernel_only distance_only
assert_kernel_only raw
assert_kernel_only permuted_edges

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename.Sweep.Polar
