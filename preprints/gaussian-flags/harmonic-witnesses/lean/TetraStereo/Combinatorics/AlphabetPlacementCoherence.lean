import TetraStereo.Combinatorics.AlphabetPlacementBlocks

/-!
# Changing the placement of an entire finite diagram

Any list of bijections between equally large bit blocks can be realized
simultaneously. The original blocks are disjoint and the new blocks are
disjoint. No separation between the old and the new layout is needed.
-/
namespace Graviterra.AlphabetPlacement
open SignedOrbit SignedSelection RankForcing
noncomputable section

namespace Sends
variable {s t u : Finset ℕ} {g h : Perm} {e : Cube s ≃ Cube t} {f : Cube t ≃ Cube u}

theorem comp (a : Sends e g) (b : Sends f h) : Sends (e.trans f) (h*g) where
  visible x := (b.visible (g.val x)).trans (congrArg f (a.visible x))
  rest x y := (a.rest x y).trans (b.rest _ _)

theorem inverse (a : Sends e g) : Sends e.symm g⁻¹ where
  visible x := by
    apply e.injective
    rw [Equiv.apply_symm_apply,← a.visible]
    change restrict t (g.val (g.val.symm x)) = _
    rw [Equiv.apply_symm_apply]
  rest x y := by
    simpa only [Equiv.apply_symm_apply] using (a.rest (g.val.symm x) (g.val.symm y)).symm

theorem fixed {p : Perm} (a : Sends (Equiv.refl (Cube s)) p)
    {l : Label} (hl : Supported s l) : rename p l = l := by
  obtain ⟨i,hi,k,hk,e⟩ := hl
  have inside (x : World) (j : ℕ) (hj : j ∈ s) :
      k.val.symm (p.val x) j = k.val.symm x j :=
    hk.2.inside _ _ (fun z hz => congrFun (a.visible x) ⟨z,hz⟩) j hj
  have rest (x y : World) :
      outside s (k.val.symm x) (k.val.symm y) ↔ outside s x y := by
    constructor <;> intro h j hj
    · simpa only [hk.2.outside _ _ hj] using h j hj
    · rw [hk.2.outside _ _ hj,hk.2.outside _ _ hj]
      exact h j hj
  refine Label.ext rfl rfl (Setoid.ext fun x y => ?_)
  obtain ⟨x,rfl⟩ := p.val.surjective x
  obtain ⟨y,rfl⟩ := p.val.surjective y
  rw [rename_rel]
  conv_lhs => rw [e]
  conv_rhs => rw [e]
  change (primitive i l.sign).r (k.val.symm x) (k.val.symm y) ↔
    (primitive i l.sign).r (k.val.symm (p.val x)) (k.val.symm (p.val y))
  cases l.sign
  · have out := (rest x y).trans ((a.rest x y).trans (rest (p.val x) (p.val y)).symm)
    constructor <;> intro h j hj
    · by_cases b : j ∈ s
      · rw [inside _ _ b,inside _ _ b]; exact h j hj
      · exact out.mp (fun z hz => h z (fun f => hz (f.symm ▸ hi))) j b
    · by_cases b : j ∈ s
      · rw [← inside x _ b,← inside y _ b]; exact h j hj
      · exact out.mpr (fun z hz => h z (fun f => hz (f.symm ▸ hi))) j b
  · change _ = _ ↔ k.val.symm (p.val x) i = k.val.symm (p.val y) i
    rw [inside _ _ hi,inside _ _ hi]

/-- The action on a supported generator depends only on the specified
bijection of visible strings, even for a negative generator. -/
theorem unique (a : Sends e g) (b : Sends e h) {l : Label} (hl : Supported s l) :
    rename g l = rename h l := by
  have c := a.comp b.inverse
  rw [Equiv.self_trans_symm] at c
  have r := congrArg (rename h) (c.fixed hl)
  rwa [← Equiv.Perm.mul_apply,← rename_mul,← mul_assoc,mul_inv_cancel,one_mul] at r

theorem away {p : Perm} (a : Within t p.val) (d : Disjoint s t) :
    Sends (Equiv.refl (Cube s)) p where
  visible x := funext fun i => a.1.outside x i (Finset.disjoint_left.mp d i.property)
  rest x y := by
    have step {p : Equiv.Perm World} (h : LocalMap t p) {x y : World}
        (o : outside s x y) : outside s (p x) (p y) := by
      intro i hi
      by_cases z : i ∈ t
      · exact h.inside _ _ (fun j hj => o j (Finset.disjoint_right.mp d hj)) i z
      · rw [h.outside _ _ z,h.outside _ _ z]
        exact o i hi
    refine ⟨step a.1,fun h => ?_⟩
    simpa using step a.2 h
end Sends

variable {ι : Type} {s t : ι → Finset ℕ}

/-- Implements the separate exchanges by one common permutation. -/
private theorem disjointMoves
    (a : Pairwise (fun i j => Disjoint (s i) (s j)))
    (b : Pairwise (fun i j => Disjoint (t i) (t j)))
    (d : ∀ i j, Disjoint (s i) (t j)) (e : ∀ i, Cube (s i) ≃ Cube (t i))
    (u : Finset ι) :
    ∃ g : Perm, (∀ i ∈ u, Sends (e i) g) ∧
      ∀ i ∉ u, Sends (Equiv.refl (Cube (s i))) g := by
  classical
  induction u using Finset.induction_on with
  | empty => exact ⟨1,by simp,fun _ _ => ⟨fun _ => rfl,fun _ _ => Iff.rfl⟩⟩
  | @insert i u hi ih =>
    obtain ⟨g,hg,rest⟩ := ih
    let p := exchange (d i i) (e i)
    have hp : Within (s i ∪ t i) p.val := exchange_within _ _
    refine ⟨p*g,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with h|h
      · subst j
        exact (rest i hi).comp (sends_exchange (d i i) (e i))
      · have ne : j ≠ i := fun h' => hi (h' ▸ h)
        exact (hg j h).comp (Sends.away hp (Finset.disjoint_union_right.mpr
          ⟨(d i j).symm,b ne⟩))
    · intro j hj
      simp only [Finset.mem_insert,not_or] at hj
      exact (rest j hj.2).comp (Sends.away hp (Finset.disjoint_union_right.mpr
        ⟨a hj.1,d j i⟩))

private theorem freshFamily [Fintype ι] (s : ι → Finset ℕ) (avoid : Finset ℕ) :
    ∃ w : ι → Finset ℕ, Pairwise (fun i j => Disjoint (w i) (w j)) ∧
      (∀ i, Disjoint avoid (w i)) ∧ (∀ i, (w i).card = (s i).card) := by
  obtain ⟨v,hv,cv⟩ := allocate (fun i => (s i).card)
  let f : ℕ ↪ ℕ := ⟨fun n => avoid.sup id + 1 + n,by intro a b; simp⟩
  refine ⟨fun i => (v i).map f,?_,?_,fun i => by simp [cv]⟩
  · intro i j ne
    exact (Finset.disjoint_map f).mpr (hv ne)
  · intro i
    apply Finset.disjoint_left.mpr
    intro x hx hm
    obtain ⟨n,_,rfl⟩ := Finset.mem_map.mp hm
    have le : avoid.sup id + 1 + n ≤ avoid.sup id :=
      Finset.le_sup (f := id) hx
    omega

theorem simultaneousMoves [Fintype ι]
    (a : Pairwise (fun i j => Disjoint (s i) (s j)))
    (b : Pairwise (fun i j => Disjoint (t i) (t j)))
    (e : ∀ i, Cube (s i) ≃ Cube (t i)) : ∃ g, ∀ i, Sends (e i) g := by
  classical
  let u := Finset.univ.biUnion s ∪ Finset.univ.biUnion t
  obtain ⟨w,hw,h,c⟩ := freshFamily s u
  have ds (i j : ι) : Disjoint (s i) (w j) :=
    Disjoint.mono_left ((Finset.subset_biUnion_of_mem s (Finset.mem_univ i)).trans
      Finset.subset_union_left) (h j)
  have dt (i j : ι) : Disjoint (t i) (w j) :=
    Disjoint.mono_left ((Finset.subset_biUnion_of_mem t (Finset.mem_univ i)).trans
      Finset.subset_union_right) (h j)
  let p (i : ι) : Cube (s i) ≃ Cube (w i) := Fintype.equivOfCardEq (by simp [Cube,c])
  obtain ⟨g,hg,_⟩ := disjointMoves a hw ds p Finset.univ
  obtain ⟨r,hr,_⟩ := disjointMoves b hw dt (fun i => (e i).symm.trans (p i)) Finset.univ
  refine ⟨r⁻¹ * g,fun i => ?_⟩
  have z := (hg i (Finset.mem_univ _)).comp (hr i (Finset.mem_univ _)).inverse
  have eq : (p i).trans ((e i).symm.trans (p i)).symm = e i := Equiv.ext fun x => by simp
  rwa [eq] at z

private theorem agreeTerm {n : ℕ} {u v : Equiv.Perm Label} {P : Label → Prop}
    (agree : ∀ l, P l → u l = v l) (a : Term Label n)
    (ha : BlockProgram.onBlock (fun _ l => P l) ∅ a) : Term.rename u a = Term.rename v a := by
  induction a with
  | zero | all => rfl
  | gen l => exact congrArg Term.gen (agree l ha)
  | join _ _ h k => exact congrArg₂ Term.join (h ha.1) (k ha.2)
  | meet _ _ h k => exact congrArg₂ Term.meet (h ha.1) (k ha.2)
  | push m _ h => exact congrArg (Term.push m) (h ha)
  | pull m _ h => exact congrArg (Term.pull m) (h ha)

/-- A finite diagram can use separate, possibly conflicting extensions
to the spectators. There is a single relabeling on the entire diagram,
so every finite matrix expression has the original rank. -/
theorem placementRank [Fintype ι]
    (a : Pairwise (fun i j => Disjoint (s i) (s j)))
    (b : Pairwise (fun i j => Disjoint (t i) (t j)))
    (e : ∀ i, Cube (s i) ≃ Cube (t i)) (σ : Equiv.Perm Label)
    (moves : ∀ i l, Supported (s i) l → ∃ p, Sends (e i) p ∧ σ l = rename p l)
    {R : Rules} (h : Output R) {n : ℕ} (term : Term Label n)
    (ht : BlockProgram.onBlock (fun _ l => ∃ i, Supported (s i) l) ∅ term) :
    R.r (Term.rename σ term) = R.r term := by
  obtain ⟨p,hp⟩ := simultaneousMoves a b e
  have eq : Term.rename σ term = Term.rename (rename p) term := by
    apply agreeTerm (P := fun l => ∃ i, Supported (s i) l) _ term ht
    rintro l ⟨i,hi⟩
    obtain ⟨g,hg,h'⟩ := moves i l hi
    exact h'.trans (hg.unique (hp i) hi)
  rw [eq]
  exact RankAction.rename_rank (R := R) ⟨_,h.action p⟩ term

#print axioms Sends.unique
#print axioms simultaneousMoves
#print axioms placementRank
end
end Graviterra.AlphabetPlacement
