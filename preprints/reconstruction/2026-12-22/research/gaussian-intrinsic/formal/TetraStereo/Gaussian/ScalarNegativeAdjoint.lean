import TetraStereo.Gaussian.ScalarNegativeScore

/-!
# Graviterra — existence of adjoints for all arithmetic endomorphisms

The graph equation on the dual space is an annihilator with one block
negated. Its first projection is injective and has rank one, so it is
surjective. The operator is recovered on the actual arithmetic space.
-/

noncomputable section
namespace Graviterra.ScalarIteration.Negative

open Set Function Hat ScalarTerms ScalarTable
variable {S T : Hat.System} {G : Type} [AddCommGroup G]
  {b : Space S →+ Space T →+ G} {X : Space S →+ Space S} {Y : Space T →+ Space T}
  {I : Type} [Fintype I] {P : Set (I → Space S)}

theorem same {P Q : Set (I → Space T)} (hp : Named P) (hq : Named Q)
    (h : P ⊆ Q) (e : rank P = rank Q) : P = Q := by
  by_contra ne
  exact (ranks T).strict hp hq h ne |>.ne e

theorem double (hb : Perfect b) (hc : Perfect b.flip) (hp : Named P) :
    perp b.flip (perp b P) = P := by
  have h := hb.balance hp
  have k := hc.balance (hb.named hp)
  exact (same hp (hc.named (hb.named hp))
    (fun _ hx _ hy => hy _ hx) (by linarith only [h,k])).symm

theorem separating (hb : Perfect b) (u : Space T) (eq : ∀ x, b x u = 0) : u = 0 := by
  let P := (univ : Set (Unit → Space S))
  have p : Named P := (ambient S).alg.full
  have a : (fun _ : Unit => u) ∈ perp b P := by
    intro x _
    simp only [Fintype.sum_unique,eq]
  have h := hb.balance p
  have m : rank P = Fintype.card Unit := (ranks S).whole
  have z : Named ({0} : Set (Unit → Space T)) := bot_has (ambient T).alg
  have r : rank ({0} : Set (Unit → Space T)) = 0 := (ranks T).empty
  have e := same z (hb.named p) (singleton_subset_iff.mpr ((ambient T).zero (hb.named p)))
    (by linarith only [m,h,r])
  rw [← e] at a
  exact congrFun (show (fun _ : Unit => u) = 0 from a) ()

theorem determined (hb : Perfect b) (u v : Space T)
    (eq : ∀ x, b x u = b x v) : u = v :=
  sub_eq_zero.mp (separating hb _ (fun x => by rw [map_sub,eq,sub_self]))

theorem adjoint_unique (hb : Perfect b) {Z : Space T →+ Space T}
    (h : Adjoint b X Y) (k : Adjoint b X Z) : Y = Z :=
  AddMonoidHom.ext fun _ => determined hb _ _ fun _ => (h _ _).symm.trans (k _ _)

def signed (X : Space S →+ Space S) (u : Unit → Space S) :=
  Sum.elim (X ∘ u) (-u)

theorem signed_has [Module ℚ (Space S)] (hx : (ambient S).alg.has (ScalarTerms.graph X)) :
    (ambient S).alg.has (plot (signed X)) := by
  let F : Space S →+ Space S := -AddMonoidHom.id (Space S)
  have neg : (ambient S).alg.has (ScalarTerms.graph F) := by
    convert (Hat.linear S).scalar (-1) using 1
    ext v
    change -v false = v true ↔ (-1 : ℚ) • v false = v true
    rw [neg_one_smul]
  exact pair_has (act_has hx) (act_has neg)

theorem signed_mem (w : Unit ⊕ Unit → Space T) :
    w ∈ perp b (signed X '' univ) ↔ ∀ x, b (X x) (w (.inl ())) = b x (w (.inr ())) := by
  have e (u : Unit → Space S) :
      (∑ i, b (signed X u i) (w i)) = 0 ↔
      b (X (u ())) (w (.inl ())) = b (u ()) (w (.inr ())) := by
    rw [Fintype.sum_sum_type,Fintype.sum_unique,Fintype.sum_unique]
    change b (X (u ())) (w (.inl ())) + b (-u ()) (w (.inr ())) = 0 ↔ _
    rw [map_neg,AddMonoidHom.neg_apply,← sub_eq_add_neg,sub_eq_zero]
  constructor
  · exact fun h x => (e (fun _ => x)).mp (h _ ⟨_,mem_univ _,rfl⟩)
  rintro h _ ⟨u,_,rfl⟩
  exact (e u).mpr (h _)

theorem adjoint [Module ℚ (Space S)] (hb : Perfect b)
    (hx : (ambient S).alg.has (ScalarTerms.graph X)) :
    ∃ Y : Space T →+ Space T, (ambient T).alg.has (ScalarTerms.graph Y) ∧ Adjoint b X Y := by
  let Q := perp b (signed X '' univ)
  have a : (ambient T).alg.has Q := hb.named (image_has (signed_has hx) (ambient S).alg.full)
  have k : rank (signed X '' univ) = 1 := by
    have e : part (signed X) univ = {0} := by
      ext v
      refine ⟨fun h => ?_,fun h => ?_⟩
      · have z : -v = 0 := funext fun i => congrFun h.2 (.inr i)
        exact neg_eq_zero.mp z
      change v = 0 at h
      exact ⟨mem_univ _,h.symm ▸ ScalarTable.map_zero (signed_has hx)⟩
    have m : rank (univ : Set (Unit → Space S)) = Fintype.card Unit := (ranks S).whole
    have n : rank (univ : Set (Unit → Space S)) = rank (signed X '' univ) +
        rank (part (signed X) univ) := nullity (ranks S) (signed_has hx) (ambient S).alg.full
    have z : rank ({0} : Set (Unit → Space S)) = 0 := (ranks S).empty
    rw [e,z,add_zero] at n
    simpa only [Fintype.card_unit,Nat.cast_one] using n.symm.trans m
  have c : rank (signed X '' univ) + rank Q = (Fintype.card (Unit ⊕ Unit) : ℝ) :=
    hb.balance (image_has (signed_has hx) (ambient S).alg.full)
  have f : rank Q = rank (select Sum.inl '' Q) := by
    apply select_rank (ranks T) a
    intro w hw h
    have p : w (.inl ()) = 0 := congrFun h ()
    have t := (signed_mem _).mp hw
    have z : w (.inr ()) = 0 :=
      separating hb _ fun x => (t x).symm.trans (by rw [p,_root_.map_zero])
    funext j
    rcases j with ⟨⟩|⟨⟩
    · exact p
    exact z
  have r : rank (univ : Set (Unit → Space T)) = Fintype.card Unit := (ranks T).whole
  have full : select Sum.inl '' Q = univ := by
    apply same (image_has (select_has (ambient T).alg Sum.inl) a)
      (ambient T).alg.full (subset_univ _)
    rw [Fintype.card_sum,Nat.cast_add,Fintype.card_unit,Nat.cast_one] at c
    rw [Fintype.card_unit,Nat.cast_one] at r
    linarith only [c,k,f,r]
  have ex (y : Space T) : ∃ z, ∀ x, b (X x) y = b x z := by
    obtain ⟨w,hw,e⟩ := full.symm.subset (mem_univ (fun _ : Unit => y))
    exact ⟨w (.inr ()),fun x => (congrArg (b (X x)) (congrFun e ()).symm).trans
      ((signed_mem _).mp hw x)⟩
  choose g hg using ex
  let Y : Space T →+ Space T := {
    toFun := g
    map_zero' := determined hb _ _ fun x => (hg 0 x).symm.trans
      ((_root_.map_zero _).trans (_root_.map_zero _).symm)
    map_add' := by
      intro y z
      apply determined hb
      intro x
      rw [← hg,map_add,map_add,hg,hg] }
  let s : Unit ⊕ Unit → Bool := Sum.elim (fun _ => false) (fun _ => true)
  have e : ScalarTerms.graph Y = {v | v ∘ s ∈ Q} := by
    ext v
    change Y (v false) = v true ↔ v ∘ s ∈ perp b (signed X '' univ)
    rw [signed_mem]
    change g (v false) = v true ↔ ∀ x, b (X x) (v false) = b x (v true)
    exact ⟨fun h x => (hg _ x).trans (congrArg (b x) h),
      fun h => determined hb _ _ fun x => (hg _ x).symm.trans (h x)⟩
  exact ⟨Y,e.symm ▸ (ambient T).alg.pull s a,fun x y => hg y x⟩

#print axioms double
#print axioms separating
#print axioms determined
#print axioms adjoint_unique
#print axioms signed_has
#print axioms signed_mem
#print axioms adjoint

end Graviterra.ScalarIteration.Negative
end
