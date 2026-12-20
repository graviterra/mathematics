import TetraStereo.Combinatorics.GridMetricPlacement

/-! # Joint closure of a placement

Paired approximants always use the same source expression on both sides.
The relation is closed under arbitrary joins and meets and every rational
direct and inverse image. This transfers simultaneous rank tests through
all real cuts, including atoms and iterated sums.
-/
namespace Graviterra.GridMetric
open Filter Topology RankForcing RankForcing.Table SignedOrbit SignedSelection CopyGrid Replication
noncomputable section
variable {S : Rules} {P : Placement} {n m : ℕ}
local notation "T" => Term.universal S
local notation "D" => Table.seqTable (Term.universal S)

def replicated (S : Rules) (P : Placement) (a : Term Label n) :=
  (Term.universal S).seqTable.realize (substitute P.plan S a)

def Follows (P : Placement) (U V : (D).family n) :=
  ∀ ε : ℝ, 0 < ε → ∃ a : Term Label n, P.applies a ∧
    (D).distance U (interpret S a) < ε ∧ (D).distance V (replicated S P a) < ε

namespace Follows
variable {U V W Z : (Term.universal S).seqTable.family n}

private lemma near (A B C : (D).family n) :
    (D).distance A C ≤ (D).distance A B + (D).distance B C := by
  rw [← (D).realize_code A,← (D).realize_code B,← (D).realize_code C,
    (D).byCodes,(D).byCodes,(D).byCodes]
  exact (D).dTri _ _ _

private lemma bound (A B : (D).family n) :
    |(D).size A - (D).size B| ≤ (D).distance A B := by
  rw [← (D).realize_code A,← (D).realize_code B,(D).byCodes,
    (D).realize_size,(D).realize_size]
  exact (D).rBound _ _

private lemma atInf (a b : (T).Seq n) :
    (D).realize a ⊓ (D).realize b = (D).realize ((D).meet a b) :=
  Subtype.ext ((D).representation.inf a b).symm

private lemma atSup (a b : (T).Seq n) :
    (D).realize a ⊔ (D).realize b = (D).realize ((D).join a b) :=
  Subtype.ext ((D).representation.sup a b).symm

private lemma nearInf (A B C E : (D).family n) :
    (D).distance (A ⊓ B) (C ⊓ E) ≤ (D).distance A C + (D).distance B E := by
  rw [← (D).realize_code A,← (D).realize_code B,← (D).realize_code C,← (D).realize_code E,
    atInf,atInf,(D).byCodes,(D).byCodes,(D).byCodes]
  exact (D).dMeet _ _ _ _

private lemma nearSup (A B C E : (D).family n) :
    (D).distance (A ⊔ B) (C ⊔ E) ≤ (D).distance A C + (D).distance B E := by
  rw [← (D).realize_code A,← (D).realize_code B,← (D).realize_code C,← (D).realize_code E,
    atSup,atSup,(D).byCodes,(D).byCodes,(D).byCodes]
  exact (D).dJoin _ _ _ _

theorem sameSize (h : Output S) (a : Follows P U V) : (D).size U = (D).size V := by
  by_contra ne
  have d := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨x,hx,p,q⟩ := a _ (half_pos d)
  have l := abs_lt.mp ((bound U (interpret S x)).trans_lt p)
  have r := abs_lt.mp ((bound V (replicated S P x)).trans_lt q)
  rw [rankInterpret] at l
  rw [replicated,(D).realize_size,h.replicate P x hx] at r
  rcases le_total ((D).size V) ((D).size U) with le|le
  · rw [abs_of_nonneg (sub_nonneg.mpr le)] at l r
    linarith only [l,r]
  rw [abs_of_nonpos (sub_nonpos.mpr le)] at l r
  linarith only [l,r]

theorem term (S : Rules) (a : Term Label n) (ok : P.applies a) :
    Follows P (interpret S a) (replicated S P a) := by
  intro ε he
  exact ⟨a,ok,by simp [distance,he],by simp [distance,he]⟩

theorem bot : Follows P (⊥ : (D).family n) ⊥ := by
  have x := term (P := P) S (.zero n) trivial
  rw [show interpret S (.zero n) = ⊥ from Subtype.ext ((D).representation.bot _),
      show replicated S P (.zero n) = ⊥ from Subtype.ext ((D).representation.bot _)] at x
  exact x

theorem top : Follows P (⊤ : (D).family n) ⊤ := by
  have x := term (P := P) S (.all n) trivial
  rw [show interpret S (.all n) = ⊤ from Subtype.ext ((D).representation.top _),
      show replicated S P (.all n) = ⊤ from Subtype.ext ((D).representation.top _)] at x
  exact x

theorem inf (a : Follows P U V) (b : Follows P W Z) : Follows P (U ⊓ W) (V ⊓ Z) := by
  intro ε he
  obtain ⟨x,hx,l,r⟩ := a _ (half_pos he)
  obtain ⟨y,hy,p,q⟩ := b _ (half_pos he)
  refine ⟨.meet x y,⟨hx,hy⟩,?_,?_⟩
  · have t := (nearInf U W (interpret S x) (interpret S y)).trans_lt ((add_lt_add l p).trans_eq (add_halves ε))
    simp only [interpret,atInf] at t
    exact t
  have t := (nearInf V Z (replicated S P x) (replicated S P y)).trans_lt ((add_lt_add r q).trans_eq (add_halves ε))
  simp only [replicated,atInf] at t
  exact t

theorem sup (a : Follows P U V) (b : Follows P W Z) : Follows P (U ⊔ W) (V ⊔ Z) := by
  intro ε he
  obtain ⟨x,hx,l,r⟩ := a _ (half_pos he)
  obtain ⟨y,hy,p,q⟩ := b _ (half_pos he)
  refine ⟨.join x y,⟨hx,hy⟩,?_,?_⟩
  · have t := (nearSup U W (interpret S x) (interpret S y)).trans_lt ((add_lt_add l p).trans_eq (add_halves ε))
    simp only [interpret,atSup] at t
    exact t
  have t := (nearSup V Z (replicated S P x) (replicated S P y)).trans_lt ((add_lt_add r q).trans_eq (add_halves ε))
  simp only [replicated,atSup] at t
  exact t

#print axioms sameSize
#print axioms inf
#print axioms sup

theorem push (a : Follows P U V) (t : Fin m → Fin n → ℚ) :
    Follows P (RankAction.image t U) (RankAction.image t V) := by
  have f (A B : (D).family n) : (D).distance (RankAction.image t A) (RankAction.image t B) ≤
      (D).distance A B := by
    rw [← (D).realize_code A,← (D).realize_code B,RankAction.image_realize,RankAction.image_realize,
      (D).byCodes,(D).byCodes]
    exact (D).dPush _ _ _
  intro ε he
  obtain ⟨x,hx,l,r⟩ := a ε he
  refine ⟨.push t x,hx,?_,?_⟩
  · have u := (f U (interpret S x)).trans_lt l
    rw [interpret,RankAction.image_realize] at u
    exact u
  have u := (f V (replicated S P x)).trans_lt r
  rw [replicated,RankAction.image_realize] at u
  exact u

theorem pull (a : Follows P U V) (t : Fin n → Fin m → ℚ) :
    Follows P (RankAction.preimage t U) (RankAction.preimage t V) := by
  have f (A B : (D).family n) : (D).distance (RankAction.preimage t A) (RankAction.preimage t B) ≤
      (D).distance A B := by
    rw [← (D).realize_code A,← (D).realize_code B,RankAction.preimage_realize,RankAction.preimage_realize,
      (D).byCodes,(D).byCodes]
    exact (D).dPull _ _ _
  intro ε he
  obtain ⟨x,hx,l,r⟩ := a ε he
  refine ⟨.pull t x,hx,?_,?_⟩
  · have u := (f U (interpret S x)).trans_lt l
    rw [interpret,RankAction.preimage_realize] at u
    exact u
  have u := (f V (replicated S P x)).trans_lt r
  rw [replicated,RankAction.preimage_realize] at u
  exact u

private lemma close {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {X Y : ι → (D).family n} (e : ∀ i, Follows P (X i) (Y i))
    (cx : Tendsto (fun i => (D).distance U (X i)) atTop (𝓝 0))
    (cy : Tendsto (fun i => (D).distance V (Y i)) atTop (𝓝 0)) : Follows P U V := by
  intro ε he
  obtain ⟨i,x,y⟩ := ((cx.eventually (gt_mem_nhds (half_pos he))).and
    (cy.eventually (gt_mem_nhds (half_pos he)))).exists
  obtain ⟨a,ok,l,r⟩ := e i _ (half_pos he)
  exact ⟨a,ok,(near U (X i) (interpret S a)).trans_lt ((add_lt_add x l).trans_eq (add_halves ε)),
    (near V (Y i) (replicated S P a)).trans_lt ((add_lt_add y r).trans_eq (add_halves ε))⟩

variable {ι : Type*}

private lemma subjoins (A : ι → (D).family n) :
    Tendsto (fun s : Finset ι => (D).distance (⨆ i, A i) (s.sup A)) atTop (𝓝 0) := by
  classical
  have le (s : Finset ι) : s.sup A ≤ ⨆ i, A i :=
    Finset.sup_le fun i _ => le_iSup A i
  have mono : Monotone (fun s : Finset ι => s.sup A) :=
    fun _ _ e => Finset.sup_mono e
  have eq : (⨆ s : Finset ι, s.sup A) = ⨆ i, A i :=
    le_antisymm (iSup_le le) (iSup_le fun i => le_iSup_of_le ({i} : Finset ι) (by simp))
  have cv := RankDirected.tendsto_iSup (D).sizeStrict (T).ascending mono
  rw [eq] at cv
  have lim := cv.const_sub ((D).size (⨆ i, A i))
  rw [sub_self] at lim
  simpa only [distance,inf_eq_right.mpr (le _),inf_eq_left.mpr (le _),sub_self,add_zero] using lim

private lemma submeets (A : ι → (D).family n) :
    Tendsto (fun s : Finset ι => (D).distance (⨅ i, A i) (s.inf A)) atTop (𝓝 0) := by
  classical
  have le (s : Finset ι) : (⨅ i, A i) ≤ s.inf A :=
    Finset.le_inf fun i _ => iInf_le A i
  have anti : Antitone (fun s : Finset ι => s.inf A) :=
    fun _ _ e => Finset.inf_mono e
  have eq : (⨅ s : Finset ι, s.inf A) = ⨅ i, A i :=
    le_antisymm (le_iInf fun i => iInf_le_of_le ({i} : Finset ι) (by simp)) (le_iInf le)
  have cv := RankDirected.tendsto_iInf (D).sizeStrict (T).descending anti
  rw [eq] at cv
  have lim := cv.sub_const ((D).size (⨅ i, A i))
  rw [sub_self] at lim
  simpa only [distance,inf_eq_right.mpr (le _),inf_eq_left.mpr (le _),sub_self,zero_add] using lim

theorem joins {A B : ι → (D).family n} (f : ∀ i, Follows P (A i) (B i)) :
    Follows P (⨆ i, A i) (⨆ i, B i) := by
  classical
  refine close (X := fun s : Finset ι => s.sup A) (Y := fun s => s.sup B)
    ?_ (subjoins A) (subjoins B)
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (bot (S := S) (P := P) (n := n))
  | insert i s _ ih => dsimp only; rw [Finset.sup_insert,Finset.sup_insert]; exact (f i).sup ih

theorem meets {A B : ι → (D).family n} (f : ∀ i, Follows P (A i) (B i)) :
    Follows P (⨅ i, A i) (⨅ i, B i) := by
  classical
  refine close (X := fun s : Finset ι => s.inf A) (Y := fun s => s.inf B)
    ?_ (submeets A) (submeets B)
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (top (S := S) (P := P) (n := n))
  | insert i s _ ih => dsimp only; rw [Finset.inf_insert,Finset.inf_insert]; exact (f i).inf ih

#print axioms push
#print axioms pull
#print axioms joins
#print axioms meets

end Follows
end
end Graviterra.GridMetric
