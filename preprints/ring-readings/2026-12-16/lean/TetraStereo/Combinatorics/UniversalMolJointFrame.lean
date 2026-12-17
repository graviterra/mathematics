import TetraStereo.Combinatorics.UniversalMolJointImage
import TetraStereo.Combinatorics.UniversalMolJointMinimum
import TetraStereo.Combinatorics.UniversalMolJointUni

/-!
# Executable normalization to an axial word over every admissible field

For a nontrivial injective arrangement take the first two labels as
origin and axis endpoint. Test transverse squared lengths at the
selected real root until a positive one is found. With no such length
all sites lie on the axis and unit normal scale suffices. Empty and
one-site inputs need no sign decision. The only branching predicate
is a strict sign at the given root, with no approximation tolerance.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
open Universal Universal.Cell UniversalCarbon HexagonStrip HexagonCage Axis
open scoped InnerProductSpace

variable {I : Type}

/-- A fixed polynomial template for each transverse Gram entry. -/
def frameG (p : I → Vec Unit) (o r i j : I) : Expr Unit :=
  let x k := minus (p k) (p o)
  sqExpr (x r) * innerExpr (x i) (x j) -
    innerExpr (x r) (x i) * innerExpr (x r) (x j)

def frameEdge (p : I → Vec Unit) (o r : I) (choice : Option I) : Word I (Expr Unit) :=
  let x k := minus (p k) (p o)
  let d := sqExpr (x r)
  let a k := innerExpr (x r) (x k)
  match choice with
  | some b => ⟨d,frameG p o r b b,a,frameG p o r b,fun i => detExpr (x r) (x b) (x i)⟩
  | none => ⟨d,1,a,fun _ => 0,fun _ => 0⟩

def frameBlank : Word I (Expr Unit) := ⟨1,1,fun _ => 0,fun _ => 0,fun _ => 0⟩

def frame (is : List I) (c : RootCode) (p : I → Vec Unit) : Word I (Expr Unit) :=
  match is with
  | o::r::xs =>
    frameEdge p o r ((o::r::xs).find? (fun i => positive c (frameG p o r i i)))
  | _ => frameBlank

private def Valid (q : I → V) (w : Word I ℝ) : Prop :=
  0 < w.d ∧ 0 < w.h ∧ Proper q w.coords ∧
    ∀ F : IntermediateField ℚ ℝ, Moment.Carries q F → Written F w

private noncomputable def decodedEdge (q : I → V) (o r : I) (choice : Option I) : Word I ℝ :=
  let x k := q k-q o
  let d := ‖x r‖^2
  let a k := ⟪x r,x k⟫_ℝ
  match choice with
  | some b => ⟨d,g (x r) (x b) (x b),a,fun i => g (x r) (x b) (x i),
      fun i => det (x r) (x b) (x i)⟩
  | none => ⟨d,1,a,fun _ => 0,fun _ => 0⟩

private theorem edge_eval (p : I → Vec Unit) (o r : I) (choice : Option I) (t : ℝ) :
    (frameEdge p o r choice).eval t =
      decodedEdge (fun i => Vec.realize (fun _ => t) (p i)) o r choice := by
  cases choice <;> simp only [frameEdge,Word.eval,decodedEdge,frameG,Expr.eval_mul,Expr.eval_sub,
    eval_sqExpr,eval_innerExpr,eval_detExpr,realize_minus,g,Expr.eval_ofNat,Nat.cast_one,Nat.cast_zero]

private theorem edge_valid (q : I → V) (o r : I) (ne : q r ≠ q o) (choice : Option I)
    (yes : ∀ i, choice = some i → 0 < g (q r-q o) (q i-q o) (q i-q o))
    (no : choice = none → ∀ i, ¬ 0 < g (q r-q o) (q i-q o) (q i-q o)) :
    Valid q (decodedEdge q o r choice) := by
  let x i := q i-q o
  let d := ‖x r‖^2
  let a i := ⟪x r,x i⟫_ℝ
  let G i j := g (x r) (x i) (x j)
  let H i j := det (x r) (x i) (x j)
  have hd : 0 < d := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ne))
  have coh : Coherent d G H := coherent (x r) x
  have e : Reads d a G H (x r) x := ⟨rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  have gm (K : IntermediateField ℚ ℝ) (m : ∀ i j, ‖q i-q j‖^2 ∈ K) (i j : I) :
      G i j ∈ K := K.sub_mem (K.mul_mem (m r o) (metric_inner_mem m i o j o))
        (K.mul_mem (metric_inner_mem m r o i o) (metric_inner_mem m r o j o))
  cases choice with
  | some b =>
    have hb : 0 < G b b := yes b rfl
    refine ⟨hd,hb,Reads.proper (q o) hd e ((coh.row b hb).decode hd a),?_⟩
    intro K carry
    obtain ⟨m,v⟩ := (written_iff K q).mp carry
    exact ⟨m r o,gm K m b b,fun i => metric_inner_mem m r o i o,gm K m b,v o r b⟩
  | none =>
    have f : Factor d G H 1 (fun _ => 0) (fun _ => 0) := by
      refine ⟨one_pos,fun i j => ?_⟩
      simpa using coh.flat hd i j (le_antisymm (le_of_not_gt (no rfl i)) (coh.diag i))
    refine ⟨hd,one_pos,Reads.proper (q o) hd e (f.decode hd a),?_⟩
    intro K carry
    have m := ((written_iff K q).mp carry).1
    exact ⟨m r o,K.one_mem,fun i => metric_inner_mem m r o i o,
      fun _ => K.zero_mem,fun _ => K.zero_mem⟩

private theorem blank_valid (q : I → V) (same : ∀ i j, q i = q j) (t : ℝ) :
    Valid q (frameBlank.eval t) := by
  simp only [frameBlank,Word.eval,Expr.eval_ofNat,Nat.cast_one,Nat.cast_zero]
  refine ⟨one_pos,one_pos,?_,fun K _ => ⟨K.one_mem,K.one_mem,fun _ => K.zero_mem,
    fun _ => K.zero_mem,fun _ => K.zero_mem⟩⟩
  cases isEmpty_or_nonempty I
  · exact ⟨LinearIsometryEquiv.refl ℝ V,0,fun _ _ _ => rfl,fun i => isEmptyElim i⟩
  obtain ⟨o⟩ := ‹Nonempty I›
  apply (sameShape_iff o _ _).mp
  constructor
  · intro i j
    rw [same i j]
    simp only [Word.coords,sub_self]
  intro i j k
  rw [volumeAt,volumeAt,same i o,same j o,same k o]
  simp only [Word.coords,sub_self]

theorem frame_spec {is : List I} {c : RootCode} {t : ℝ} {p : I → Vec Unit}
    (full : ∀ i, i ∈ is) (nd : is.Nodup) (h : Represents c t)
    (inj : Function.Injective (fun i => Vec.realize (fun _ => t) (p i))) :
    let w := (frame is c p).eval t
    let q := fun i => Vec.realize (fun _ => t) (p i)
    0 < w.d ∧ 0 < w.h ∧ Proper q w.coords ∧
      ∀ F : IntermediateField ℚ ℝ, Moment.Carries q F → Written F w := by
  let q := fun i => Vec.realize (fun _ => t) (p i)
  change Valid q ((frame is c p).eval t)
  rcases is with _ | ⟨o, _ | ⟨r,xs⟩⟩
  · exact blank_valid q (fun i => False.elim (List.not_mem_nil (full i))) t
  · apply blank_valid
    intro i j
    exact congrArg q ((List.mem_singleton.mp (full i)).trans (List.mem_singleton.mp (full j)).symm)
  rw [frame,edge_eval]
  have ne : q r ≠ q o := fun eq => (List.nodup_cons.mp nd).1
    (List.mem_cons.mpr (.inl (inj eq).symm))
  have test (i : I) : positive c (frameG p o r i i) = true ↔
      0 < g (q r-q o) (q i-q o) (q i-q o) := by
    simp only [positive_iff h,frameG,Expr.eval_sub,Expr.eval_mul,eval_sqExpr,
      eval_innerExpr,realize_minus,q,g]
  apply edge_valid q o r ne
  · intro i pick
    have chosen := List.find?_some pick
    exact (test i).mp chosen
  exact fun none i pos => List.find?_eq_none.mp none i (full i) ((test i).mpr pos)

assert_kernel_only frame_spec

/-- The same executable word is defined over precisely the coefficient
fields that can carry the pose, independently of the input coordinates. -/
theorem frame_written_iff {is : List I} {c : RootCode} {t : ℝ} {p : I → Vec Unit}
    (full : ∀ i, i ∈ is) (nd : is.Nodup) (h : Represents c t)
    (inj : Function.Injective (fun i => Vec.realize (fun _ => t) (p i)))
    (F : IntermediateField ℚ ℝ) :
    Written F ((frame is c p).eval t) ↔
      Moment.Carries (fun i => Vec.realize (fun _ => t) (p i)) F := by
  obtain ⟨hd,hh,eq,w⟩ := frame_spec full nd h inj
  exact ⟨fun m => ⟨_,hd,hh,m,eq⟩,w F⟩

assert_kernel_only frame_written_iff

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
