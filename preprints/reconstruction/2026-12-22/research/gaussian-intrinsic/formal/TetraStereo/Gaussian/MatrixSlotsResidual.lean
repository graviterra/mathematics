import TetraStereo.Gaussian.ShearDyadicResidual

/-!
# Graviterra — the orbit bound with an arbitrary vertical space

For a family of separated residuals, the total excess of nullities
over the nullity of the input projection is bounded by output arity.
Only the forward image identity on each residual kernel is needed.
No injectivity of the input projection is assumed.
-/

noncomputable section
namespace Graviterra.MatrixSlots.Residual
open Function Set ScalarMeets ScalarTable ScalarTerms

variable {V I J E : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} [Fintype I] [Fintype J] {P : Set (I → V)}
  {A : E → (I → V) →+ (J → V)} {B : (I → V) →+ (J → V)}

theorem excess (T : Ranks H) (R : ScalarTable.Residual H P A B) (s : Finset E) :
    (∑ a ∈ s, (S.G.d (part (A a) P) - S.G.d (part B P))) ≤ (Fintype.card J : ℝ) := by
  classical
  suffices ∃ W : Set (I → V), H.alg.has W ∧ W ⊆ P ∧
      (∀ b, b ∉ s → A b '' W = B '' W) ∧
      (∑ a ∈ s, (S.G.d (part (A a) P) - S.G.d (part B P))) ≤ S.G.d (B '' W) by
    obtain ⟨_,hw,_,_,cost⟩ := this
    exact cost.trans (bound T (image_has R.head hw))
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨{0},bot_has H.alg,singleton_subset_iff.mpr (H.zero R.dom),
      fun _ _ => by rw [zero_map,zero_map],?_⟩
    rw [Finset.sum_empty,zero_map,T.empty]
  | @insert a s hna ih =>
    obtain ⟨W,hw,hwP,out,cost⟩ := ih
    let K := part (A a) P
    let L := plus W K
    have hk := part_has (R.eqns a) R.dom
    have hl : H.alg.has L := plus_has T hw hk
    have sub : L ⊆ P := by
      rintro _ ⟨u,hu,v,hv,rfl⟩
      simpa only [zero_sub,sub_neg_eq_add] using
        H.diff R.dom (hwP hu) (H.diff R.dom (H.zero R.dom) hv.1)
    refine ⟨L,hl,sub,?_,?_⟩
    · intro b hb
      rw [Finset.mem_insert,not_or] at hb
      unfold L K
      rw [plus_image,plus_image,out b hb.2,R.cross a b (Ne.symm hb.1)]
    have ker : part (A a) L = K := by
      refine Subset.antisymm (fun _ h => ⟨sub h.1,h.2⟩) ?_
      intro v hv
      exact ⟨⟨0,H.zero hw,v,hv,zero_add _⟩,hv.2⟩
    have img : A a '' L = B '' W := by
      rw [← out a hna]
      apply Subset.antisymm
      · rintro _ ⟨_,⟨u,hu,v,hv,rfl⟩,rfl⟩
        exact ⟨u,hu,by rw [map_add,hv.2,add_zero]⟩
      rintro _ ⟨u,hu,rfl⟩
      exact ⟨u,⟨u,hu,0,H.zero hk,add_zero _⟩,rfl⟩
    have h₁ := nullity T (R.eqns a) hl
    rw [ker,img] at h₁
    have h₂ := nullity T R.head hl
    have h₃ := mono T (part_has R.head hl) (part_has R.head R.dom)
      (fun _ h => ⟨sub h.1,h.2⟩)
    rw [Finset.sum_insert hna]
    unfold K at h₁
    linarith only [h₁,h₂,h₃,cost]

#print axioms excess

variable {D : Old V} {C : E → V →+ V} {q : ℕ → E} {U : ℕ → V →+ V}

lemma shift (T : Ranks H) {L : V ≃+ V} (hl : H.alg.has (ScalarTerms.graph L))
    (hp : H.alg.has P) (hs : ∀ u ∈ P, L ∘ u ∈ P)
    {X Y : V →+ V} (hx : H.alg.has (ScalarTerms.graph X))
    (e : ∀ x, L (X x) = Y (L x)) (i o : J → I) :
    S.G.d (part (residual i o Y) P) = S.G.d (part (residual i o X) P) := by
  have he : act L.toAddMonoidHom I '' part (residual i o X) P =
      part (residual i o Y) P := by
    apply Subset.antisymm
    · rintro _ ⟨u,⟨hu,h⟩,rfl⟩
      refine ⟨hs u hu,(res_zero ..).mpr ?_⟩
      exact fun j => (congrArg L ((res_zero ..).mp h j)).trans (e _)
    rintro w ⟨hw,hg⟩
    obtain ⟨u,hu,rfl⟩ := (stabilized T hl hp hs).symm.subset hw
    refine ⟨u,⟨hu,(res_zero ..).mpr ?_⟩,rfl⟩
    exact fun j => L.injective (((res_zero ..).mp hg j).trans (e _).symm)
  rw [← he]
  exact rank_act T hl (part_has (minus_has T (select_has H.alg o) (map_has hx i)) hp)

theorem vertical (M : Setup H D C q U) (hp : H.alg.has P)
    (keep : ∀ Z : V →+ V, H.alg.has (ScalarTerms.graph Z) → Preserves D Z →
      ∀ u ∈ P, Z ∘ u ∈ P)
    (i o : J → I) :
    S.G.d (part (residual i o (U 0)) P) ≤ S.G.d (part (select i) P) := by
  have F : Family H U := ⟨fun n => M.joint.has (.inr n),
    fun n m => M.joint.commute (.inr n) (.inr m),
    fun n m h => M.joint.sep (.inr n) (.inr m) (Sum.inr_injective.ne h)⟩
  have st : Stable U P := fun n => keep _ (F.has n) (M.keepU n)
  have same (n : ℕ) : S.G.d (part (residual i o (U n)) P) =
      S.G.d (part (residual i o (U 0)) P) := by
    obtain ⟨L,hl,ho,e,_⟩ := M.orbit n
    exact shift M.ranks hl hp (keep L.toAddMonoidHom hl ho) (F.has 0) e i o
  by_contra! h
  have pos := sub_pos.mpr h
  obtain ⟨n,hn⟩ := exists_nat_gt ((Fintype.card J : ℝ) /
    (S.G.d (part (residual i o (U 0)) P) - S.G.d (part (select i) P)))
  have b := excess M.ranks (separated M.ranks F i o hp st) (Finset.range n)
  simp only [same,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at b
  exact (not_lt_of_ge b) ((div_lt_iff₀ pos).mp hn)

#print axioms shift
#print axioms vertical

end Graviterra.MatrixSlots.Residual
