import TetraStereo.Combinatorics.UniversalGermTrial

/-! # Spherical sections at any real parameter

The list of candidate pairs is exactly the one used by the rational
solver. Selecting a pair needs no arithmetic on the heights. This
version allows irrational parameters, including isolated feasible ones.
-/
namespace TetraStereo.Combinatorics.Universal.Patch.Fiber
open HexagonStrip Germ
open scoped InnerProductSpace
noncomputable section

def rad (r : Moving) (t : ℝ) : ℝ := r.base + r.rate*t

def face (t : ℝ) (r : Moving) : Face := ⟨lift r.a,r.s * Real.sqrt (rad r t)⟩

/-- Reject negative radicands even when the signed coefficient is zero. -/
def Realizable (L : List Moving) (t : ℝ) : Prop :=
  (∀ r ∈ L, 0 ≤ rad r t) ∧ ∃ m, Feasible (L.map (face t)) m

theorem rad_rat (r : Moving) (x : ℚ) : rad r x = ((Moving.get x r).rad : ℝ) := by
  simp [rad,Moving.get]

theorem face_rat (x : ℚ) (r : Moving) : face x r = (Moving.get x r).face := by
  rw [face,rad_rat]
  rfl

theorem realizable_rat (L : List Moving) (x : ℚ) :
    Realizable L x ↔ Valid (L.map (Moving.get x)) ∧
      ∃ m, Feasible ((L.map (Moving.get x)).map Row.face) m := by
  simp only [Realizable,Valid,List.forall_mem_map,rad_rat,Rat.cast_nonneg,Row.Valid,
    List.map_map,show face (x : ℝ) = Row.face ∘ Moving.get x from funext (face_rat x)]

theorem group_valid (L : List Moving) (t : ℝ) (ok : ∀ r ∈ L, 0 ≤ rad r t)
    (p : Moving × Moving) (hp : p ∈ groups L) : 0 ≤ rad p.1 t ∧ 0 ≤ rad p.2 t := by
  rcases List.mem_cons.mp hp with rfl|e
  · simp [rad,fixed,eX,eY]
  obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp e
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
  refine ⟨ok r hr,?_⟩
  rcases List.mem_cons.mp hs with rfl|m
  · simp [rad,aux,fixed,side]
  exact ok s m

private theorem aux_good (r : Moving) (n : lift r.a ≠ 0) :
    lift (aux r).a ≠ 0 ∧ ⟪lift r.a,lift (aux r).a⟫_ℝ = 0 := by
  change lift (cross r.a (if r.a 0 = 0 then eX.a else eY.a)) ≠ 0 ∧
    ⟪lift r.a,lift (cross r.a (if r.a 0 = 0 then eX.a else eY.a))⟫_ℝ = 0
  rw [lift_cross]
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

def Binds (t : ℝ) (p : Moving × Moving) (x : V) :=
  cp (lift p.1.a) (lift p.2.a) ≠ 0 ∧
  ⟪lift p.1.a,x⟫_ℝ = (face t p.1).h ∧ ⟪lift p.2.a,x⟫_ℝ = (face t p.2).h

/-- On the whole sphere and on a whole circle, sample an auxiliary pair.
Otherwise connectedness exposes another independent binding inequality. -/
theorem choose_group (L : List Moving) (t : ℝ)
    (yes : ∃ m, Feasible (L.map (face t)) m) :
    ∃ p ∈ groups L, ∃ m, Feasible (L.map (face t)) m ∧ Binds t p m := by
  let K := L.map (face t)
  by_cases all : ∀ m : V, ‖m‖^2 = 1 → Pass K m
  · let z : V := !₂[0,0,1]
    have u : ‖z‖^2 = 1 := by
      simp only [← real_inner_self_eq_norm_sq,PiLp.inner_apply,Fin.sum_univ_succ]
      norm_num [z,Matrix.cons_val_two]
    refine ⟨(fixed eX,fixed eY),List.mem_cons_self,z,⟨u,all z u⟩,?_,?_,?_⟩
    · intro h
      have c := congrArg (fun x : V => x 2) h
      norm_num [fixed,eX,eY,cp,lift,Matrix.cons_val_two] at c
    all_goals
      norm_num [fixed,eX,eY,z,lift,face,PiLp.inner_apply,Fin.sum_univ_succ,Matrix.cons_val_two]
  push Not at all
  obtain ⟨x,u,g,f,hf,c,h⟩ := boundary _ sphere_connected K yes all
  have n := cuts_nonzero c (g f hf)
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hf
  let S := {y : V | ‖y‖^2 = 1 ∧ ⟪lift r.a,y⟫_ℝ = (face t r).h}
  have mem (s : Moving) (hs : s ∈ aux r :: L) : (r,s) ∈ groups L :=
    List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨s,hs,rfl⟩⟩)
  by_cases full : ∀ y ∈ S, Pass K y
  · obtain ⟨nz,ab⟩ := aux_good r n
    obtain ⟨y,o,a,b⟩ := circle_sample _ _ n x u h _ nz ab
    refine ⟨(r,aux r),mem _ List.mem_cons_self,y,⟨o,full y ⟨o,a⟩⟩,
      independent n nz ab,a,?_⟩
    simpa [face,aux,fixed,side] using b
  push Not at full
  obtain ⟨y,⟨o,e⟩,ok,z,hz,k,l⟩ :=
    boundary S (circle_connected _ _ n) K ⟨x,⟨u,h⟩,g⟩ full
  have ind := cuts_independent n k e (ok z hz)
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hz
  exact ⟨(r,s),mem s (List.mem_cons_of_mem _ hs),y,⟨o,ok⟩,ind,e,l⟩

assert_kernel_only realizable_rat
assert_kernel_only group_valid
assert_kernel_only choose_group
end
end TetraStereo.Combinatorics.Universal.Patch.Fiber
