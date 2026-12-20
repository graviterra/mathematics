import TetraStereo.Combinatorics.RankComplete

/-! Work on the actual range of the representation. An order limit here
is relative to this distinguished family of subspaces. -/
namespace Graviterra.RankForcing.Table
open RationalPoints Filter Topology
noncomputable section
open Classical
variable {U : ℕ → Type} {W : Type*} [AddCommGroup W] [Module ℚ W]
    (T : Table U W) {n m : ℕ}

def family (n : ℕ) : Sublattice (Rel T.Space n) where
  carrier := Set.range T.representation.rel
  supClosed' := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    exact ⟨_,T.representation.sup a b⟩
  infClosed' := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    exact ⟨_,T.representation.inf a b⟩

instance bounded : BoundedOrder (T.family n) where
  top := ⟨⊤,_,T.representation.top n⟩
  le_top a := show a.val ≤ ⊤ from le_top
  bot := ⟨⊥,_,T.representation.bot n⟩
  bot_le a := show ⊥ ≤ a.val from bot_le

def realize (a : U n) : T.family n := ⟨_,a,rfl⟩
def code (a : T.family n) : U n :=
  Classical.choose (show ∃ b, T.representation.rel b = a.val from a.property)
lemma code_spec (a : T.family n) : T.representation.rel (T.code a) = a.val :=
  Classical.choose_spec (show ∃ b, T.representation.rel b = a.val from a.property)
lemma realize_code (a : T.family n) : T.realize (T.code a) = a := Subtype.ext (T.code_spec a)

def size (a : T.family n) : ℝ := T.r (T.code a)
lemma measuredBy {a : T.family n} {x : U n} (e : T.representation.rel x = a.val) :
    T.size a = T.r x := T.representation.rankEq _ _ ((T.code_spec a).trans e.symm)
lemma realize_size (a : U n) : T.size (T.realize a) = T.r a := T.measuredBy rfl
lemma sizeTop : T.size (⊤ : T.family n) = n :=
  (T.measuredBy (a := ⊤) (T.representation.top n)).trans (T.norm n)
lemma sizeBot (z : ∀ n, T.r (T.zero n) = 0) : T.size (⊥ : T.family n) = 0 :=
  (T.measuredBy (a := ⊥) (T.representation.bot n)).trans (z n)

lemma sizeInf (a b : T.family n) :
    T.size (a ⊓ b) = T.r (T.meet (T.code a) (T.code b)) :=
  T.measuredBy (by rw [T.representation.inf,T.code_spec,T.code_spec]; rfl)
lemma sizeSup (a b : T.family n) :
    T.size (a ⊔ b) = T.r (T.join (T.code a) (T.code b)) :=
  T.measuredBy (by rw [T.representation.sup,T.code_spec,T.code_spec]; rfl)
lemma sizeMod (a b : T.family n) :
    T.size (a ⊔ b) + T.size (a ⊓ b) = T.size a + T.size b := by
  rw [T.sizeInf,T.sizeSup,add_comm,T.modular]; rfl

lemma codeLe {a b : T.family n} (e : a ≤ b) :
    T.representation.rel (T.code a) ≤ T.representation.rel (T.code b) := by
  rw [T.code_spec,T.code_spec]
  exact e

lemma sizeStrict : StrictMono (T.size (n := n)) := by
  intro a b h
  have le : T.size a ≤ T.size b := sub_nonneg.mp ((T.nested (T.codeLe h.le)) ▸
    T.dLo (T.code a) (T.code b))
  refine lt_of_le_of_ne le fun e => h.not_ge ?_
  have f : T.loss (T.code b) (T.code a) = 0 := by
    unfold loss
    rw [← T.sizeInf,inf_eq_right.mpr h.le,e]
    exact sub_self _
  have g := (T.representation.inc _ _).mpr f
  rw [T.code_spec,T.code_spec] at g
  exact g

lemma stableChain (x : ℕ → T.family n) (h : Monotone x ∨ Antitone x) :
    T.Stable (fun i => T.code (x i)) := by
  have cv : CauchySeq (fun i => T.size (x i)) := by
    rcases h with h|h
    · exact (tendsto_atTop_ciSup (T.sizeStrict.monotone.comp h)
        ⟨T.size (⊤ : T.family n),by rintro _ ⟨i,rfl⟩; exact T.sizeStrict.monotone le_top⟩).cauchySeq
    · exact (tendsto_atTop_ciInf (T.sizeStrict.monotone.comp_antitone h)
        ⟨T.size (⊥ : T.family n),by rintro _ ⟨i,rfl⟩; exact T.sizeStrict.monotone bot_le⟩).cauchySeq
  intro ε he
  obtain ⟨k,hk⟩ := Metric.cauchySeq_iff.mp cv ε he
  refine ⟨k,fun i hi j hj => ?_⟩
  have comp : x i ≤ x j ∨ x j ≤ x i := by
    rcases h with h|h
    · exact (le_total i j).imp (@h _ _) (@h _ _)
    · exact (le_total j i).imp (@h _ _) (@h _ _)
  rcases comp with e|e
  · rw [T.nested (T.codeLe e)]
    exact lt_of_le_of_lt (le_abs_self _) (by rw [← Real.dist_eq]; exact hk j hj i hi)
  · rw [T.dSym,T.nested (T.codeLe e)]
    exact lt_of_le_of_lt (le_abs_self _) (by rw [← Real.dist_eq]; exact hk i hi j hj)

theorem ascending (x : ℕ → T.seqTable.family n) (hx : Monotone x) :
    ∃ a, IsLUB (Set.range x) a ∧ Tendsto (fun i => T.seqTable.size (x i))
       atTop (𝓝 (T.seqTable.size a)) := by
  obtain ⟨a,ha⟩ := T.complete _ (T.seqTable.stableChain x (.inl hx))
  refine ⟨T.seqTable.realize a, ⟨?_,?_⟩,?_⟩
  · rintro _ ⟨i,rfl⟩
    rw [← T.seqTable.realize_code (x i)]
    apply T.seqTable.orderClosed (T.seqTable.fixed _) ha
    exact (eventually_ge_atTop i).mono fun j hj => T.seqTable.codeLe (hx hj)
  · intro b hb
    rw [← T.seqTable.realize_code b]
    apply T.seqTable.orderClosed ha (T.seqTable.fixed _)
    exact Eventually.of_forall fun j => T.seqTable.codeLe (hb ⟨j,rfl⟩)
  · rw [T.seqTable.realize_size]
    exact T.seqTable.converges ha

theorem descending (x : ℕ → T.seqTable.family n) (hx : Antitone x) :
    ∃ a, IsGLB (Set.range x) a ∧ Tendsto (fun i => T.seqTable.size (x i))
       atTop (𝓝 (T.seqTable.size a)) := by
  obtain ⟨a,ha⟩ := T.complete _ (T.seqTable.stableChain x (.inr hx))
  refine ⟨T.seqTable.realize a, ⟨?_,?_⟩,?_⟩
  · rintro _ ⟨i,rfl⟩
    rw [← T.seqTable.realize_code (x i)]
    apply T.seqTable.orderClosed ha (T.seqTable.fixed _)
    exact (eventually_ge_atTop i).mono fun j hj => T.seqTable.codeLe (hx hj)
  · intro b hb
    rw [← T.seqTable.realize_code b]
    apply T.seqTable.orderClosed (T.seqTable.fixed _) ha
    exact Eventually.of_forall fun j => T.seqTable.codeLe (hb ⟨j,rfl⟩)
  · rw [T.seqTable.realize_size]
    exact T.seqTable.converges ha

#print axioms ascending
#print axioms descending
#print axioms sizeStrict
end
end Graviterra.RankForcing.Table
