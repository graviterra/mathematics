import TetraStereo.Combinatorics.UniversalMolJointRename

/-!
# Which changes of labels preserve a colored molecular graph?

A vertex color can include an element, isotope, charge or a persistent
atom label. The color of each ordered pair records any bond information,
including absence. Both directions and the diagonal are tested.

The search assigns the vertices in reverse list order. It rejects a
partial assignment as soon as two images coincide, a color changes or a
pair of assigned sites fails a directed edge test. Every automorphism
occurs exactly once. No condition on the cycle structure is required.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename

variable {n : ℕ} {A B : Type} [DecidableEq A] [DecidableEq B]
    (v : Fin n → A) (e : Fin n → Fin n → B)

namespace Search

def accepts (a : Fin n) (xs : List (Fin n)) (g : Fin n → Fin n) (y : Fin n) : Bool :=
  decide (v y = v a ∧ e y y = e a a) &&
    xs.all fun i => decide (y ≠ g i ∧ e y (g i) = e a i ∧ e (g i) y = e i a)

def extend (a : Fin n) (xs : List (Fin n)) (g : Fin n → Fin n) :=
  ((List.finRange n).filter (accepts v e a xs g)).map fun y => Function.update g a y

def candidates : List (Fin n) → List (Fin n → Fin n)
  | [] => [id]
  | a :: xs => (candidates xs).flatMap (extend v e a xs)

theorem mem_extend (a : Fin n) (xs : List (Fin n)) (f g : Fin n → Fin n) :
    f ∈ extend v e a xs g ↔
      ∃ y, ((v y = v a ∧ e y y = e a a) ∧
        ∀ i ∈ xs, y ≠ g i ∧ e y (g i) = e a i ∧ e (g i) y = e i a) ∧
        Function.update g a y = f := by
  simp [extend,accepts,List.all_eq_true]

theorem sound (xs : List (Fin n)) (hn : xs.Nodup) (f : Fin n → Fin n)
    (hf : f ∈ candidates v e xs) :
    (∀ i, i ∉ xs → f i = i) ∧
    (∀ i ∈ xs, v (f i) = v i) ∧
    ∀ i ∈ xs, ∀ j ∈ xs, (f i = f j → i = j) ∧ e (f i) (f j) = e i j := by
  induction xs generalizing f with
  | nil =>
    simp [candidates] at hf
    simp [hf]
  | cons a xs ih =>
    obtain ⟨ha,nd⟩ := List.nodup_cons.mp hn
    obtain ⟨g,hg,ext⟩ := List.mem_flatMap.mp hf
    obtain ⟨y,⟨⟨hy,hyy⟩,edge⟩,rfl⟩ := (mem_extend v e _ _ _ _).mp ext
    obtain ⟨out,c,d⟩ := ih nd g hg
    have ne (i) (hi : i ∈ xs) : i ≠ a := fun eq => ha (eq ▸ hi)
    refine ⟨?_,?_,?_⟩
    · intro i hi
      simp only [List.mem_cons,not_or] at hi
      rw [Function.update_of_ne hi.1,out i hi.2]
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|h
      · rw [Function.update_self,hy]
      rw [Function.update_of_ne (ne i h),c i h]
    intro i hi j hj
    rcases List.mem_cons.mp hi with rfl|h
    · rcases List.mem_cons.mp hj with rfl|k
      · simp [hyy]
      rw [Function.update_self,Function.update_of_ne (ne j k)]
      exact ⟨fun eq => ((edge j k).1 eq).elim,(edge j k).2.1⟩
    rcases List.mem_cons.mp hj with rfl|k
    · rw [Function.update_of_ne (ne i h),Function.update_self]
      exact ⟨fun eq => ((edge i h).1 eq.symm).elim,(edge i h).2.2⟩
    rw [Function.update_of_ne (ne i h),Function.update_of_ne (ne j k)]
    exact d i h j k

theorem complete (f : Fin n → Fin n) (inj : Function.Injective f)
    (c : ∀ i, v (f i) = v i) (d : ∀ i j, e (f i) (f j) = e i j)
    (xs : List (Fin n)) (hn : xs.Nodup) :
    ∃ g ∈ candidates v e xs, ∀ i ∈ xs, g i = f i := by
  induction xs with
  | nil => exact ⟨id,by simp [candidates],by simp⟩
  | cons a xs ih =>
    obtain ⟨ha,nd⟩ := List.nodup_cons.mp hn
    obtain ⟨g,hg,agree⟩ := ih nd
    have ne (i) (hi : i ∈ xs) : i ≠ a := fun eq => ha (eq ▸ hi)
    refine ⟨Function.update g a (f a),List.mem_flatMap.mpr ⟨g,hg,
      (mem_extend v e _ _ _ _).mpr ⟨f a,⟨⟨c a,d a a⟩,?_⟩,rfl⟩⟩,?_⟩
    · intro i hi
      rw [agree i hi]
      exact ⟨inj.ne (ne i hi).symm,d a i,d i a⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|h
    · rw [Function.update_self]
    rw [Function.update_of_ne (ne i h),agree i h]

theorem nodup (xs : List (Fin n)) (hn : xs.Nodup) :
    (candidates v e xs).Nodup := by
  induction xs with
  | nil => simp [candidates]
  | cons a xs ih =>
    obtain ⟨ha,nd⟩ := List.nodup_cons.mp hn
    refine List.nodup_flatMap.mpr ⟨fun g _ => ?_,List.Pairwise.imp_of_mem ?_ (ih nd)⟩
    · apply List.Nodup.map _ ((List.nodup_finRange _).filter _)
      intro y z eq
      simpa using congrFun eq a
    intro g h hg hh ne f hfg hfh
    obtain ⟨y,_,eq⟩ := (mem_extend v e _ _ _ _).mp hfg
    obtain ⟨z,_,ep⟩ := (mem_extend v e _ _ _ _).mp hfh
    apply ne
    funext i
    by_cases hi : i = a
    · subst i
      exact ((sound v e xs nd g hg).1 a ha).trans ((sound v e xs nd h hh).1 a ha).symm
    simpa only [Function.update_of_ne hi] using congrFun (eq.trans ep.symm) i

theorem mem_all (g : Fin n → Fin n) :
    g ∈ candidates v e (List.finRange n) ↔
      Function.Bijective g ∧ (∀ i, v (g i) = v i) ∧ ∀ i j, e (g i) (g j) = e i j := by
  constructor
  · intro h
    obtain ⟨_,c,d⟩ := sound v e _ (List.nodup_finRange n) g h
    simp only [List.mem_finRange,forall_const] at c d
    exact ⟨Finite.injective_iff_bijective.mp (fun i j => (d i j).1),c,
      fun i j => (d i j).2⟩
  rintro ⟨bij,c,d⟩
  obtain ⟨f,hf,h⟩ := complete v e g bij.1 c d _ (List.nodup_finRange n)
  rwa [← show f = g from funext (fun i => h i (List.mem_finRange i))]

end Search

def graph : Scheme n where
  moves := Search.candidates v e (List.finRange n)
  identity := (Search.mem_all v e id).mpr ⟨Function.bijective_id,fun _ => rfl,fun _ _ => rfl⟩
  comp := by
    intro g h hg hh
    obtain ⟨bg,cg,dg⟩ := (Search.mem_all v e g).mp hg
    obtain ⟨bh,ch,dh⟩ := (Search.mem_all v e h).mp hh
    exact (Search.mem_all v e _).mpr ⟨bg.comp bh,fun i => (cg (h i)).trans (ch i),
      fun i j => (dg (h i) (h j)).trans (dh i j)⟩
  inverse := by
    intro g hg
    obtain ⟨bg,cg,dg⟩ := (Search.mem_all v e g).mp hg
    let u := Equiv.ofBijective g bg
    have cancels (i) : g (u.symm i) = i := u.apply_symm_apply i
    refine ⟨u.symm,(Search.mem_all v e _).mpr ⟨u.symm.bijective,?_,?_⟩,
      funext cancels,funext u.symm_apply_apply⟩
    · intro i
      exact (cg (u.symm i)).symm.trans (congrArg v (cancels i))
    intro i j
    rw [← dg (u.symm i) (u.symm j),cancels,cancels]

theorem mem_graph (g : Fin n → Fin n) :
    g ∈ (graph v e).moves ↔
      Function.Bijective g ∧ (∀ i, v (g i) = v i) ∧ ∀ i j, e (g i) (g j) = e i j :=
  Search.mem_all v e g

theorem nodup_graph : (graph v e).moves.Nodup :=
  Search.nodup v e _ (List.nodup_finRange n)

assert_kernel_only Search.sound
assert_kernel_only Search.complete
assert_kernel_only mem_graph
assert_kernel_only nodup_graph

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename
