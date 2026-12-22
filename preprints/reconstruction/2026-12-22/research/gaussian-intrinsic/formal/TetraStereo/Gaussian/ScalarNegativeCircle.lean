import TetraStereo.Gaussian.ScalarNegativeCover

/-!
# Graviterra — separating symmetric forms on finite abelian groups

Split one cyclic summand, restrict to the kernel of its projection and
continue by induction on the group order. Adding the resulting pairings
in the circle gives a separating form on the full group.
-/

noncomputable section
namespace Graviterra.ScalarIteration.Negative.Grid

open Set Function
variable {V : Type} [AddCommGroup V] {n : ℕ} [NeZero n]
  (r : V →+ ZMod n) (s : ZMod n →+ V) (e : LeftInverse r s)

def correction (e : LeftInverse r s) : V →+ r.ker where
  toFun x := ⟨x - s (r x),by rw [AddMonoidHom.mem_ker,map_sub,e _,sub_self]⟩
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by
    change a+b - s (r (a+b)) = (a - s (r a)) + (b - s (r b))
    rw [map_add,map_add]
    abel)

omit [NeZero n] in
theorem correction_on (e : LeftInverse r s) (x : r.ker) : correction r s e x = x := by
  apply Subtype.ext
  change x.val - s (r x.val) = x.val
  rw [show r x.val = 0 from x.property,map_zero,sub_zero]

omit [NeZero n] in
theorem correction_section (e : LeftInverse r s) (t : ZMod n) : correction r s e (s t) = 0 := by
  apply Subtype.ext
  change s t - s (r (s t)) = 0
  rw [e _,sub_self]

def combine (e : LeftInverse r s) (b : r.ker →+ r.ker →+ UnitAddCircle) :
    V →+ V →+ UnitAddCircle where
  toFun x := {
    toFun y := ZMod.toAddCircle (r x * r y) + b (correction r s e x) (correction r s e y)
    map_zero' := by simp
    map_add' := by intros; simp only [map_add,mul_add]; abel }
  map_zero' := by ext; simp
  map_add' := by
    intro x y
    apply AddMonoidHom.ext
    intro z
    change ZMod.toAddCircle (r (x+y) * r z) +
        b (correction r s e (x+y)) (correction r s e z) =
      ZMod.toAddCircle (r x * r z) + b (correction r s e x) (correction r s e z) +
      (ZMod.toAddCircle (r y * r z) + b (correction r s e y) (correction r s e z))
    rw [map_add,add_mul,map_add,map_add,map_add,AddMonoidHom.add_apply]
    abel

theorem separates_combine (e : LeftInverse r s) {b : r.ker →+ r.ker →+ UnitAddCircle}
    (h : Separates b) : Separates (combine r s e b) := by
  intro x hx
  have a (y) : ZMod.toAddCircle (r x * r y) +
      b (correction r s e x) (correction r s e y) = 0 := hx y
  have f : r x = 0 := by
    apply ZMod.toAddCircle_injective n
    have z := a (s 1)
    rw [e _,mul_one,correction_section,map_zero,add_zero] at z
    exact z.trans (map_zero _).symm
  have g : correction r s e x = 0 := by
    apply h
    intro y
    have z := a y.val
    rw [correction_on,f,zero_mul,map_zero,zero_add] at z
    exact z
  exact congrArg Subtype.val ((correction_on r s e ⟨x,f⟩).symm.trans g)

theorem split_off (V : Type) [AddCommGroup V] [Finite V] [Nontrivial V] :
    ∃ (n : ℕ) (_ : NeZero n) (r : V →+ ZMod n) (s : ZMod n →+ V),
      LeftInverse r s ∧ Nat.card r.ker < Nat.card V := by
  letI := Fintype.ofFinite V
  let n := AddMonoid.exponent V
  have h : ∀ v : V, n • v = 0 := AddMonoid.exponent_nsmul_eq_zero
  have a : ∃ x : V, addOrderOf x = n :=
    Monoid.exists_orderOf_eq_exponent (G := Multiplicative V) Monoid.ExponentExists.of_finite
  obtain ⟨x,ord⟩ := a
  obtain ⟨r,hr⟩ := retract h x ord
  let s := generator h x
  have e : LeftInverse r s := by
    intro y
    obtain ⟨z,rfl⟩ := ZMod.intCast_surjective y
    rw [← Int.smul_one_eq_cast,map_zsmul,map_zsmul,show s 1 = x from generator_one h x,
      hr]
  refine ⟨n,inferInstance,r,s,e,lt_of_not_ge fun hc => ?_⟩
  have k : r.ker = ⊤ := AddSubgroup.eq_top_of_le_card r.ker hc
  have t : (1:ZMod n) = 0 := hr.symm.trans (show x ∈ r.ker by rw [k]; exact AddSubgroup.mem_top _)
  have one : (1:ℕ) • x = 0 := by
    rw [one_smul,← generator_one h x,t,map_zero]
  have j : n ∣ 1 := ord ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr one
  exact (AddMonoid.one_lt_exponent (G := V)).not_ge (Nat.le_of_dvd Nat.one_pos j)

theorem circle_pair (V : Type) [AddCommGroup V] [Finite V] :
    ∃ b : V →+ V →+ UnitAddCircle, Balanced b ∧ ∀ x y, b x y = b y x := by
  let χ : AddChar UnitAddCircle ℂ := Circle.coeHom.compAddChar AddCircle.toCircle_addChar
  have hi : Injective χ := Subtype.coe_injective.comp (AddCircle.injective_toCircle one_ne_zero)
  suffices H : ∃ b : V →+ V →+ UnitAddCircle, Separates b ∧ ∀ x y, b x y = b y x by
    obtain ⟨b,h,k⟩ := H
    exact ⟨b,balance h χ hi,k⟩
  induction hd : Nat.card V using Nat.strong_induction_on generalizing V with
  | h d ih =>
    cases subsingleton_or_nontrivial V with
    | inl sub => exact ⟨0,fun x _ => Subsingleton.elim x 0,fun _ _ => rfl⟩
    | inr nt =>
      obtain ⟨n,_,r,s,e,lt⟩ := split_off V
      obtain ⟨b,h,k⟩ := ih _ (lt.trans_eq hd) r.ker rfl
      refine ⟨_,separates_combine r s e h,fun x y => ?_⟩
      change ZMod.toAddCircle (r x * r y) + b (correction r s e x) (correction r s e y) =
        ZMod.toAddCircle (r y * r x) + b (correction r s e y) (correction r s e x)
      rw [mul_comm,k]

#print axioms correction_on
#print axioms correction_section
#print axioms separates_combine
#print axioms split_off
#print axioms circle_pair

end Graviterra.ScalarIteration.Negative.Grid
end
