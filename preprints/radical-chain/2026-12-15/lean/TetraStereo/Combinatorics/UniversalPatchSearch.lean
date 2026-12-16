import TetraStereo.Combinatorics.UniversalPatchRat
import TetraStereo.Combinatorics.UniversalPatchCircle

/-! # Quadratically many candidate pairs suffice for any finite family

If every point on the sphere works, use the poles. Otherwise a binding
plane can be found. On that section either a second independent plane
binds, or a perpendicular auxiliary plane samples the entire section.
All original inequalities are retained when testing the candidate.
-/
namespace TetraStereo.Combinatorics.Universal.Patch
open HexagonStrip
open scoped InnerProductSpace

def eX : Row := ⟨![1,0,0],0,0⟩
def eY : Row := ⟨![0,1,0],0,0⟩
def side (r : Row) : Row :=
  ⟨cross r.a (if r.a 0 = 0 then eX.a else eY.a),0,0⟩

def pairs (L : List Row) : List (Row × Row) :=
  (eX,eY) :: L.flatMap fun r => (side r :: L).map (r,·)

theorem size (L : List Row) : (pairs L).length = 1 + L.length * (L.length+1) := by
  simp only [pairs,List.length_cons,List.length_flatMap,
    List.length_map]
  simp [List.map_const',Nat.add_comm]

theorem pair_valid (L : List Row) (ok : ∀ r ∈ L, r.Valid) (p : Row × Row)
    (hp : p ∈ pairs L) : p.1.Valid ∧ p.2.Valid := by
  rcases List.mem_cons.mp hp with rfl|e
  · exact ⟨le_rfl,le_rfl⟩
  obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp e
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
  refine ⟨ok r hr,?_⟩
  rcases List.mem_cons.mp hs with rfl|m
  · exact le_rfl
  exact ok s m

private theorem side_good (r : Row) (n : lift r.a ≠ 0) :
    lift (side r).a ≠ 0 ∧ ⟪lift r.a,lift (side r).a⟫_ℝ = 0 := by
  rw [side,lift_cross]
  refine ⟨?_,by rw [real_inner_comm,Hinge.normal_left]⟩
  intro bad
  obtain ⟨k,h⟩ := Hinge.parallel_of_normal_zero n bad
  have g := congrArg (fun x : V => x 0) h
  have f := congrArg (fun x : V => x 1) h
  by_cases e : r.a 0 = 0
  · simp [e,eX,lift] at g
  simp [e,eY,lift] at g
  simp [e,eY,lift,g] at f

private theorem independent {a b : V} (n : a ≠ 0) (m : b ≠ 0)
    (e : ⟪a,b⟫_ℝ = 0) : cp a b ≠ 0 := by
  intro k
  obtain ⟨t,h⟩ := Hinge.parallel_of_normal_zero n k
  exact Hinge.normal_nonparallel m (by rwa [real_inner_comm]) ⟨t,h⟩

def Binds (p : Row × Row) (x : V) :=
  cp (lift p.1.a) (lift p.2.a) ≠ 0 ∧
  ⟪lift p.1.a,x⟫_ℝ = p.1.face.h ∧ ⟪lift p.2.a,x⟫_ℝ = p.2.face.h

theorem choose_pair (L : List Row) (yes : ∃ m, Feasible (L.map Row.face) m) :
    ∃ p ∈ pairs L, ∃ m, Feasible (L.map Row.face) m ∧ Binds p m := by
  let K := L.map Row.face
  by_cases all : ∀ m : V, ‖m‖^2 = 1 → Pass K m
  · let z : V := !₂[0,0,1]
    have u : ‖z‖^2 = 1 := by
      simp only [← real_inner_self_eq_norm_sq,PiLp.inner_apply,Fin.sum_univ_succ]
      norm_num [z,Matrix.cons_val_two]
    refine ⟨(eX,eY),List.mem_cons_self, z,⟨u,all z u⟩,?_,?_,?_⟩
    · intro h
      have c := congrArg (fun x : V => x 2) h
      norm_num [eX,eY,cp,lift,Matrix.cons_val_two] at c
    all_goals norm_num [eX,eY,z,lift,Row.face,PiLp.inner_apply,Fin.sum_univ_succ,Matrix.cons_val_two]
  push Not at all
  obtain ⟨x,u,g,f,hf,c,h⟩ := boundary _ sphere_connected K yes all
  have n := cuts_nonzero c (g f hf)
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hf
  let S := {y : V | ‖y‖^2 = 1 ∧ ⟪lift r.a,y⟫_ℝ = r.face.h}
  have mem (s : Row) (hs : s ∈ side r :: L) : (r,s) ∈ pairs L :=
    List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨s,hs,rfl⟩⟩)
  by_cases full : ∀ y ∈ S, Pass K y
  · obtain ⟨nz,ab⟩ := side_good r n
    obtain ⟨y,o,a,b⟩ := circle_sample _ _ n x u h _ nz ab
    refine ⟨(r,side r),mem _ List.mem_cons_self,y,⟨o,full y ⟨o,a⟩⟩,
      independent n nz ab,a,?_⟩
    simpa [side,Row.face] using b
  push Not at full
  obtain ⟨y,⟨o,e⟩,ok,z,hz,k,l⟩ :=
    boundary S (circle_connected _ _ n) K ⟨x,⟨u,h⟩,g⟩ full
  have ind := cuts_independent n k e (ok z hz)
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hz
  exact ⟨(r,s),mem s (List.mem_cons_of_mem _ hs),y,⟨o,ok⟩,ind,e,l⟩

assert_kernel_only size
assert_kernel_only pair_valid
assert_kernel_only choose_pair
end TetraStereo.Combinatorics.Universal.Patch
