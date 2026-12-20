import TetraStereo.Combinatorics.GridMetricAction

/-! # Block support survives arbitrary grid limits

A witness is a Cauchy sequence consisting entirely of local finite terms.
This retains matrix independence under formation of metric sums.
-/
namespace Graviterra.GridMetric
open Filter Topology Set RankForcing RankForcing.Table SignedOrbit SignedSelection
noncomputable section

variable {S : Rules} {n m : ℕ} {b c : Finset ℕ}

def Block (b : Finset ℕ) (U : (Term.universal S).seqTable.family n) :=
  ∃ a : (Term.universal S).Seq n, (Term.universal S).seqTable.realize a = U ∧ ∀ k, BlockProgram.onBlock Supported b (a.val k)

variable {U V : (Term.universal S).seqTable.family n}

theorem blockTerm {a : Term Label n} (h : BlockProgram.onBlock Supported b a) :
    Block b (interpret S a) := ⟨(Term.universal S).const a,rfl,fun _ => h⟩

theorem blockZero : Block b (⊥ : (Term.universal S).seqTable.family n) :=
  ⟨(Term.universal S).seqTable.zero n,Subtype.ext ((Term.universal S).seqTable.representation.bot _),fun _ => trivial⟩

theorem blockFull : Block b (⊤ : (Term.universal S).seqTable.family n) :=
  ⟨(Term.universal S).seqTable.all n,Subtype.ext ((Term.universal S).seqTable.representation.top _),fun _ => trivial⟩

theorem Block.inf (h : Block b U) (k : Block b V) : Block b (U ⊓ V) := by
  obtain ⟨x,rfl,u⟩ := h
  obtain ⟨y,rfl,v⟩ := k
  exact ⟨(Term.universal S).seqTable.meet x y,Subtype.ext ((Term.universal S).seqTable.representation.inf _ _),fun i => ⟨u i,v i⟩⟩

theorem Block.sup (h : Block b U) (k : Block b V) : Block b (U ⊔ V) := by
  obtain ⟨x,rfl,u⟩ := h
  obtain ⟨y,rfl,v⟩ := k
  exact ⟨(Term.universal S).seqTable.join x y,Subtype.ext ((Term.universal S).seqTable.representation.sup _ _),fun i => ⟨u i,v i⟩⟩

theorem blockLimit {f : ℕ → (Term.universal S).seqTable.family n} (hf : ∀ i, Block b (f i))
    (cv : Tendsto (fun i => (Term.universal S).seqTable.size (f i)) atTop (𝓝 ((Term.universal S).seqTable.size U)))
    (comp : ∀ i, f i ≤ U ∨ U ≤ f i) : Block b U := by
  have near (i : ℕ) : ∃ a : Term Label n, BlockProgram.onBlock Supported b a ∧
      (Term.universal S).seqTable.d ((Term.universal S).const a) ((Term.universal S).seqTable.code (f i)) < 1/((i:ℝ)+1) := by
    obtain ⟨v,e,l⟩ := hf i
    obtain ⟨k,hk⟩ := (Term.universal S).dense v (1/((i:ℝ)+1)) (by positivity)
    refine ⟨v.val k,l k,?_⟩
    have eq : (Term.universal S).seqTable.representation.rel v ≤ (Term.universal S).seqTable.representation.rel ((Term.universal S).seqTable.code (f i)) := by
      rw [(Term.universal S).seqTable.code_spec]
      exact (congrArg Subtype.val e).le
    have a := (Term.universal S).seqTable.nested eq
    rw [← (Term.universal S).seqTable.realize_size v,e] at a
    exact ((Term.universal S).seqTable.dTri _ v _).trans_lt (by simpa only [size,sub_self,add_zero,a] using hk k le_rfl)
  choose a loc bound using near
  have close : (Term.universal S).seqTable.Approaches (fun i => (Term.universal S).const (a i)) ((Term.universal S).seqTable.code U) := by
    intro ε he
    obtain ⟨k,hk⟩ := eventually_atTop.mp ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds (half_pos he))).and (Metric.tendsto_nhds.mp cv _ (half_pos he)))
    refine ⟨k,fun i hi => ?_⟩
    obtain ⟨le,lt⟩ := hk i hi
    rw [Real.dist_eq,abs_lt] at lt
    have d : (Term.universal S).seqTable.d ((Term.universal S).seqTable.code (f i)) ((Term.universal S).seqTable.code U) < ε/2 := by
      rcases comp i with l|l
      · rw [(Term.universal S).seqTable.nested ((Term.universal S).seqTable.codeLe l),sub_lt_iff_lt_add]
        change (Term.universal S).seqTable.size U < ε/2 + (Term.universal S).seqTable.size (f i)
        linarith only [lt]
      rw [(Term.universal S).seqTable.dSym,(Term.universal S).seqTable.nested ((Term.universal S).seqTable.codeLe l)]
      exact lt.2
    exact ((Term.universal S).seqTable.dTri _ ((Term.universal S).seqTable.code (f i)) _).trans_lt
      ((add_lt_add ((bound i).trans le) d).trans_eq (add_halves ε))
  have flip : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ i ≥ k,
      (Term.universal S).seqTable.d ((Term.universal S).seqTable.code U) ((Term.universal S).const (a i)) < ε := by
    intro ε he
    obtain ⟨k,hk⟩ := close ε he
    exact ⟨k,fun i hi => by rw [(Term.universal S).seqTable.dSym]; exact hk i hi⟩
  have stable := (Term.universal S).seqTable.transfer ((Term.universal S).seqTable.const ((Term.universal S).seqTable.code U)).property flip
  have stable' : (Term.universal S).Stable a := by simpa only [Stable,(Term.universal S).constD] using stable
  let w : (Term.universal S).Seq n := ⟨a,stable'⟩
  have dense : (Term.universal S).seqTable.Approaches (fun i => (Term.universal S).const (a i)) w := (Term.universal S).dense w
  refine ⟨w,?_,loc⟩
  rw [← (Term.universal S).seqTable.realize_code U]
  exact le_antisymm ((Term.universal S).seqTable.orderClosed dense close (Eventually.of_forall fun _ => le_rfl))
    ((Term.universal S).seqTable.orderClosed close dense (Eventually.of_forall fun _ => le_rfl))


private theorem closeSup {L : Type*} [CompleteLattice L] (r : L → ℝ)
    (strict : StrictMono r) (up : RankDirected.Ascending r)
    (F : L → Prop) (zero : F ⊥) (join : ∀ {a b}, F a → F b → F (a ⊔ b))
    (limit : ∀ {f : ℕ → L} {a}, (∀ i, F (f i)) →
      Tendsto (fun i => r (f i)) atTop (𝓝 (r a)) → (∀ i, f i ≤ a) → F a)
    {s : Set L} (hs : ∀ u ∈ s, F u) : F (sSup s) := by
  classical
  obtain ⟨u,_,a,h,l,c⟩ := RankDirected.finiteSubjoins strict up s
  rw [← h.unique (isLUB_sSup s)]
  refine limit (f := fun n => (u n).sup Subtype.val) ?_ c (fun i => l.1 ⟨i,rfl⟩)
  intro i
  change F ((u i).sup Subtype.val)
  induction u i using Finset.induction_on with
  | empty => simpa using zero
  | @insert x t h ih => rw [Finset.sup_insert]; exact join (hs _ x.property) ih

theorem blockSup {s : Set ((Term.universal S).seqTable.family n)} (h : ∀ u ∈ s, Block b u) : Block b (sSup s) :=
  closeSup (Term.universal S).seqTable.size (Term.universal S).seqTable.sizeStrict (Term.universal S).ascending (Block b) blockZero (fun a b => a.sup b)
    (fun hf cv le => blockLimit hf cv (fun i => .inl (le i))) h

theorem blockInf {s : Set ((Term.universal S).seqTable.family n)} (h : ∀ u ∈ s, Block b u) : Block b (sInf s) := by
  let r := fun x : ((Term.universal S).seqTable.family n)ᵒᵈ => -(Term.universal S).seqTable.size (OrderDual.ofDual x)
  have strict : StrictMono r := fun _ _ lt => neg_lt_neg ((Term.universal S).seqTable.sizeStrict lt)
  have up : RankDirected.Ascending r := by
    intro f hf
    obtain ⟨a,g,cv⟩ := (Term.universal S).descending (fun i => OrderDual.ofDual (f i)) (fun _ _ e => hf e)
    exact ⟨OrderDual.toDual a,g.dual,cv.neg⟩
  refine closeSup r strict up (fun x => Block b (OrderDual.ofDual x)) blockFull
    (fun a b => a.inf b) ?_ (s := OrderDual.ofDual ⁻¹' s) h
  intro f a hf cv le
  exact blockLimit (f := fun i => OrderDual.ofDual (f i)) hf
    (by simpa only [r,neg_neg] using cv.neg) (fun i => .inr (le i))

theorem blockISup {ι : Sort*} {f : ι → (Term.universal S).seqTable.family n} (h : ∀ i, Block b (f i)) :
    Block b (⨆ i, f i) := blockSup (by rintro _ ⟨i,rfl⟩; exact h i)

theorem blockIInf {ι : Sort*} {f : ι → (Term.universal S).seqTable.family n} (h : ∀ i, Block b (f i)) :
    Block b (⨅ i, f i) := blockInf (by rintro _ ⟨i,rfl⟩; exact h i)


theorem blockProduct (h : Output S) (dis : Disjoint b c)
    {X : (Term.universal S).seqTable.family m} {Y : (Term.universal S).seqTable.family n} (hx : Block b X) (hy : Block c Y) :
    ∃ W : (Term.universal S).seqTable.family (m*n), W.val = boxSpace X.val Y.val ∧
      (Term.universal S).seqTable.size W = (Term.universal S).seqTable.size X * (Term.universal S).seqTable.size Y := by
  obtain ⟨x,rfl,u⟩ := hx
  obtain ⟨y,rfl,v⟩ := hy
  have eq := BlockProgram.independentLimits h.boxes x y
    (fun i => ⟨b,c,dis,u i,v i⟩)
  refine ⟨(Term.universal S).seqTable.realize ((Term.universal S).seqTable.box x y),eq.1,?_⟩
  rw [(Term.universal S).seqTable.realize_size,(Term.universal S).seqTable.realize_size,(Term.universal S).seqTable.realize_size]
  exact eq.2 _ eq.1

theorem blockFactor (h : Output S) (dis : Disjoint b c)
    {X Y : (Term.universal S).seqTable.family 1} (hx : Block b X) (hy : Block c Y) :
    (termRank S).r (X ⊓ Y) = (termRank S).r X * (termRank S).r Y := by
  obtain ⟨x,rfl,u⟩ := hx
  obtain ⟨y,rfl,v⟩ := hy
  have eq : ∀ k, (Term.universal S).r ((Term.universal S).meet (x.val k) (y.val k)) =
      (Term.universal S).r (x.val k) * (Term.universal S).r (y.val k) := by
    intro k
    exact (CopyGrid.scalarBox S _ _).symm.trans (BlockProgram.factor h.boxes dis (u k) (v k))
  change (Term.universal S).seqTable.size _ = (Term.universal S).seqTable.size _ * (Term.universal S).seqTable.size _
  rw [← show (Term.universal S).seqTable.realize ((Term.universal S).seqTable.meet x y) = (Term.universal S).seqTable.realize x ⊓ (Term.universal S).seqTable.realize y from
    Subtype.ext ((Term.universal S).seqTable.representation.inf _ _), (Term.universal S).seqTable.realize_size, (Term.universal S).seqTable.realize_size, (Term.universal S).seqTable.realize_size]
  exact tendsto_nhds_unique_of_eventuallyEq ((Term.universal S).limR_spec ((Term.universal S).seqTable.meet x y))
    (((Term.universal S).limR_spec x).mul ((Term.universal S).limR_spec y)) (Eventually.of_forall eq)

def Based (b : Finset ℕ) (A : Flag (termRank S)) := ∀ t, Block b (A.cut t)

theorem basedPrimitive (h : Output S) {l : Label} (hl : Supported b l) :
    Based b (primitiveFlag h l) := by
  intro t
  change Block b (Replication.extendQ (fun p => interpret S (axis l p)) t)
  apply blockInf
  rintro _ ⟨p,_,rfl⟩
  exact blockTerm (a := axis l p) (supported_axis hl p)

theorem Based.plus {A B : Flag (termRank S)} (ha : Based b A) (hb : Based b B) :
    Based b (GridMetric.plus (realized S) A B) := by
  intro t
  change Block b (Replication.sumCut A.cut B.cut t)
  exact blockIInf (fun _ => blockISup fun p => blockISup fun q =>
    blockISup fun _ => (ha p).inf (hb q))

theorem Based.scale {A : Flag (termRank S)} (ha : Based b A) (a : ℝ) :
    Based b (GridMetric.scale (realized S) a A) := by
  intro t
  by_cases e : 0 < a
  · rw [scaledCut _ _ e]; exact ha _
  rw [GridMetric.scale,dif_neg e]
  change Block b (if t ≤ 0 then ⊤ else ⊥)
  split
  · exact blockFull
  · exact blockZero

#print axioms blockSup
#print axioms blockInf
#print axioms blockProduct
#print axioms blockFactor
#print axioms Based.plus

end
end Graviterra.GridMetric
