import TetraStereo.Combinatorics.UniversalMolJointCombine

/-!
# From indexed real roots to one indexed root

Pins need only be consistent. Labels can repeat. No operation tests
irreducibility, computes a splitting field or searches unbounded syntax.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
open Universal Universal.Cell

variable {α : Type}

structure Bundle (α : Type) where
  code : RootCode
  terms : List (α × Scalar)

def liftPair (s : Scalar) (a : α × Scalar) : α × Scalar :=
  (a.1,Join.substE (fun _ => s) a.2)

def attach (i : α) (z : Bundle α) (m : Fork) : Bundle α :=
  ⟨m.code,(i,m.right)::z.terms.map (liftPair m.left)⟩

def pack : Choice.Record α → Bundle α
  | [] => ⟨zeroCode,[]⟩
  | (i,c)::r =>
    let z := pack r
    attach i z (combine z.code c)

theorem pack_tags (r : Choice.Record α) :
    (pack r).terms.map Prod.fst = r.map Prod.fst := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    obtain ⟨i,c⟩ := a
    rw [pack,attach,List.map_cons,List.map_map,List.map_cons,← ih]
    rfl

variable [DecidableEq α]

def lookup : List (α × Scalar) → α → Scalar
  | [], _ => 0
  | (j,u)::ts, i => if i = j then u else lookup ts i

theorem lookup_lift (ts : List (α × Scalar)) (s : Scalar) (i : α) :
    lookup (ts.map (liftPair s)) i = Join.substE (fun _ => s) (lookup ts i) := by
  induction ts with
  | nil => rfl
  | cons a ts ih =>
    obtain ⟨j,u⟩ := a
    by_cases h : i = j <;> simp only [List.map_cons,liftPair,lookup,h,if_true,if_false,ih]

theorem pack_spec {r : Choice.Record α} {x : α → ℝ} (h : Choice.States r x) :
    ∃ t, Represents (pack r).code t ∧ ∀ i ∈ r.map Prod.fst,
      (lookup (pack r).terms i).eval (fun _ => t) = x i := by
  induction r with
  | nil => exact ⟨0,zeroCode_spec,by simp⟩
  | cons a r ih =>
    obtain ⟨j,c⟩ := a
    obtain ⟨u,hu,g⟩ := ih fun a m => h a (List.mem_cons_of_mem _ m)
    have hj : Represents c (x j) := h (j,c) List.mem_cons_self
    obtain ⟨t,⟨ht,hl,hr⟩,_⟩ := combine_spec hu hj
    refine ⟨t,ht,fun i m => ?_⟩
    simp only [pack,attach,lookup]
    split
    next e => subst i; exact hr
    next ne =>
      rw [lookup_lift,Join.eval_substE,hl]
      exact g i ((List.mem_cons.mp (show i ∈ j::r.map Prod.fst from m)).resolve_left ne)

assert_kernel_only pack_tags
assert_kernel_only lookup_lift
assert_kernel_only pack_spec
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
