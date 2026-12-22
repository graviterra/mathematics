import TetraStereo.Gaussian.ScalarNegativeAdjoint

/-!
# Graviterra — reversing an entire rational diagram

The annihilator sends sums to intersections and rational substitutions
to transpose images. A one-coordinate projection corresponds to setting
that coordinate to zero. Perfectness in both directions gives an
involution on labels and an isometry for the rank distance.
-/

noncomputable section
namespace Graviterra.ScalarIteration.Negative

open Set Function Hat ScalarTerms ScalarTable ScalarWitness
variable {S T : Hat.System} {G : Type} [AddCommGroup G]
  {b : Space S →+ Space T →+ G} {D : Old (Space S)}
  {I J : Type} [Fintype I] [Fintype J] {P Q : Set (I → Space S)}

theorem annihilate_sum (hp : Named P) (hq : Named Q) :
    perp b (plus P Q) = perp b P ∩ perp b Q := by
  apply Subset.antisymm
  · intro w hw
    constructor
    · exact fun u hu => hw _ ⟨u,hu,0,(ambient S).zero hq,add_zero _⟩
    exact fun u hu => hw _ ⟨0,(ambient S).zero hp,u,hu,zero_add _⟩
  rintro w ⟨u,v⟩ _ ⟨x,hx,y,hy,rfl⟩
  simp only [Pi.add_apply,map_add,AddMonoidHom.add_apply,Finset.sum_add_distrib,u _ hx,v _ hy,
    add_zero]

theorem isometry (hb : Perfect b) (hp : Named P) (hq : Named Q) :
    ScalarTable.dist (ranked T) (perp b P) (perp b Q) = ScalarTable.dist (ranked S) P Q := by
  rw [ScalarTable.dist,ScalarTable.dist,← annihilate_sum hp hq]
  have m : rank (plus P Q) + rank (P ∩ Q) = rank P + rank Q := modular (ranks S) hp hq
  change rank (perp b P) + rank (perp b Q) - 2 * rank (perp b (plus P Q)) =
    rank P + rank Q - 2 * rank (P ∩ Q)
  linarith only [m,hb.balance hp,hb.balance hq,hb.balance (plus_has (ranks S) hp hq)]

structure Dual (b : Space S →+ Space T →+ G) (D : Old (Space S)) (R : Set (I → Space T)) : Prop where
  get : ∀ [Fintype I], ∃ P : Set (I → Space S), D.has P ∧ R = perp b P

theorem witness {R : Set (I → Space T)} (h : Dual b D R) :
    ∃ P : Set (I → Space S), D.has P ∧ R = perp b P := h.get

theorem dual (b : Space S →+ Space T →+ G) (hp : D.has P) : Dual b D (perp b P) :=
  by
    let c := (inferInstance : Fintype I)
    constructor
    intro t
    cases Subsingleton.elim c t
    exact ⟨P,hp,rfl⟩

omit [Fintype I] in
theorem dual_full : Dual b D (univ : Set (I → Space T)) := by
  constructor
  intro _
  refine ⟨{0},bot_has D,?_⟩
  ext w
  exact ⟨fun _ _ e => by
    change _ = 0 at e
    subst_vars
    simp,fun _ => mem_univ _⟩

omit [Fintype I] in
theorem dual_drop (hd : InAmbient (ambient S) D) (hb : Perfect b) (hc : Perfect b.flip)
    {R : Set (Option I → Space T)} (hr : Named R) (h : Dual b D R) :
    Dual b D (ScalarSyntax.drop R) := by
  constructor
  intro _
  have o : D.has (perp b.flip R) := by
    obtain ⟨P,hp,e⟩ := witness h
    rw [e,double hb hc (hd hp)]
    exact hp
  let A := select some '' R
  have a : Named A := image_has (select_has (ambient T).alg some) hr
  have e : perp b.flip A = {x : I → Space S | plug x 0 ∈ perp b.flip R} := by
    ext x
    have u (y : Option I → Space T) :
        (∑ i, b.flip (y i) (plug x 0 i)) = ∑ i, b.flip (select some y i) (x i) := by
      rw [Fintype.sum_option]
      change b.flip (y none) 0 + _ = _
      rw [_root_.map_zero,zero_add]
      rfl
    apply Iff.intro
    · intro p y hy
      exact (u y).trans (p _ ⟨y,hy,rfl⟩)
    rintro p _ ⟨y,hy,rfl⟩
    exact (u y).symm.trans (p _ hy)
  refine ⟨perp b.flip A,?_,?_⟩
  · rw [e]
    have s := D.sub (fun j : Option I => j) o
    exact s
  rw [drop_eq]
  exact (double hc hb a).symm

variable [Module ℚ (Space S)] (l : WithLinear D ℚ)
include l

omit [Fintype J] in
theorem dual_pull (f : I → Option J) {R : Set (I → Space T)} (h : Dual b D R) :
    Dual b D {w : J → Space T | plug w 0 ∘ f ∈ R} := by
  classical
  constructor
  intro _
  obtain ⟨P,hp,rfl⟩ := witness h
  let A (j : J) (i : I) : ℚ := if f i = some j then 1 else 0
  have e (x : I → Space S) (w : J → Space T) :
      (∑ j, b (ScalarMatrixRules.matrix A x j) (w j)) =
      ∑ i, b (x i) ((plug w 0 ∘ f) i) := by
    unfold ScalarMatrixRules.matrix
    simp only [map_sum,AddMonoidHom.finset_sum_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [comp_apply]
    cases h : f i with
    | none =>
      change _ = b (x i) 0
      rw [_root_.map_zero]
      apply Finset.sum_eq_zero
      intro j _
      have z : A j i = 0 := if_neg (by rw [h]; exact nofun)
      rw [z]
      exact (congrArg (fun x => b x (w j)) (zero_smul ℚ (x i))).trans
        (DFunLike.congr_fun b.map_zero (w j))
    | some j =>
      rw [Finset.sum_eq_single j]
      · have z : A j i = 1 := if_pos h
        rw [z]
        exact congrArg (fun x => b x (w j)) (one_smul ℚ (x i))
      · intro k _ hk
        have z : A k i = 0 := if_neg (by rw [h]; exact mt Option.some.inj hk.symm)
        rw [z]
        exact (congrArg (fun x => b x (w k)) (zero_smul ℚ (x i))).trans
          (DFunLike.congr_fun b.map_zero (w k))
      exact fun hn => (hn (Finset.mem_univ _)).elim
  refine ⟨_,ScalarMatrixRules.image l A hp,?_⟩
  ext w
  constructor
  · rintro hw _ ⟨x,hx,rfl⟩
    exact (e x w).trans (hw _ hx)
  exact fun hw x hx => (e x w).symm.trans (hw _ ⟨x,hx,rfl⟩)

omit [Fintype I] in
theorem dual_inter (hd : InAmbient (ambient S) D)
    {R L : Set (I → Space T)} (hr : Dual b D R) (hl : Dual b D L) :
    Dual b D (R ∩ L) := by
  constructor
  intro _
  obtain ⟨P,hp,rfl⟩ := witness hr
  obtain ⟨Q,hq,rfl⟩ := witness hl
  exact ⟨_,ScalarMatrixRules.sum l hp hq,(annihilate_sum (hd hp) (hd hq)).symm⟩

omit l in
theorem rat [Module ℚ (Space T)] (b : Space S →+ Space T →+ G)
    (q : ℚ) (x : Space S) (y : Space T) : b (q • x) y = b x (q • y) := by
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  let z := (q.den : ℚ)⁻¹ • x
  have e : q.den • z = x := by rw [← Nat.cast_smul_eq_nsmul ℚ]; exact smul_inv_smul₀ hd _
  have m : q • (q.den • z) = q.num • z := by
    rw [← Nat.cast_smul_eq_nsmul ℚ,← mul_smul,mul_comm,Rat.den_mul_eq_num,
      Int.cast_smul_eq_zsmul]
  have n : q.den • (q • y) = q.num • y := by
    rw [← Nat.cast_smul_eq_nsmul ℚ,← mul_smul,Rat.den_mul_eq_num,Int.cast_smul_eq_zsmul]
  rw [← e,m,map_zsmul,map_nsmul,AddMonoidHom.zsmul_apply,AddMonoidHom.nsmul_apply,
    ← map_zsmul,← map_nsmul,n]

theorem dual_scalar [Module ℚ (Space T)] (hb : Perfect b) (q : ℚ) :
    Dual b D (ScalarTerms.graph (fun x => q • x)) := by
  let c := (inferInstance : Fintype Bool)
  constructor
  intro t
  cases Subsingleton.elim c t
  let A (i : Bool) (_ : Unit) : ℚ := if i then 1 else -q
  refine ⟨_,ScalarMatrixRules.image l A D.full,?_⟩
  ext w
  have e (x : Unit → Space S) :
      (∑ j, b (ScalarMatrixRules.matrix A x j) (w j)) = b (x ()) (w true - q • w false) := by
    rw [Fintype.sum_bool,map_sub,← rat]
    simp [ScalarMatrixRules.matrix,A,sub_eq_add_neg]
  constructor
  · rintro h _ ⟨x,_,rfl⟩
    change q • w false = w true at h
    rw [e,h,sub_self,_root_.map_zero]
  intro h
  exact determined hb _ _ fun x => by
    have z := (e (fun _ => x)).symm.trans (h _ ⟨_,mem_univ _,rfl⟩)
    exact (sub_eq_zero.mp ((map_sub (b x) _ _).symm.trans z)).symm

theorem dual_add (hb : Perfect b) :
    Dual b D {w : Option Bool → Space T | w (some false) + w (some true) = w none} := by
  let c := (inferInstance : Fintype (Option Bool))
  constructor
  intro t
  cases Subsingleton.elim c t
  let A (i : Option Bool) (_ : Unit) : ℚ := if i = none then 1 else -1
  refine ⟨_,ScalarMatrixRules.image l A D.full,?_⟩
  ext w
  have e (x : Unit → Space S) :
      (∑ j, b (ScalarMatrixRules.matrix A x j) (w j)) =
      b (x ()) (w none - (w (some false) + w (some true))) := by
    rw [Fintype.sum_option,Fintype.sum_bool,map_sub,map_add]
    simp [ScalarMatrixRules.matrix,A,sub_eq_add_neg,add_comm]
  constructor
  · rintro h _ ⟨x,_,rfl⟩
    change w (some false) + w (some true) = w none at h
    rw [e,h,sub_self,_root_.map_zero]
  intro h
  exact determined hb _ _ fun x => by
    have z := (e (fun _ => x)).symm.trans (h _ ⟨_,mem_univ _,rfl⟩)
    exact (sub_eq_zero.mp ((map_sub (b x) _ _).symm.trans z)).symm

#print axioms annihilate_sum
#print axioms isometry
#print axioms dual_drop
#print axioms dual_pull
#print axioms dual_inter
#print axioms rat
#print axioms dual_scalar
#print axioms dual_add

end Graviterra.ScalarIteration.Negative
end
