import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Data.Finset.Lattice.Fold

/-!
# From sequential rank completeness to arbitrary joins and meets

Use strict rank to replace a directed family by a sequence with the same
least upper bound. The sequence need not be cofinal. Joining each term
with a fixed member cannot increase the limiting rank. Apply this to
finite subjoins, and use the opposite order for infima.
-/
noncomputable section
namespace Graviterra.RankDirected
open Filter Set
open scoped Topology

section
variable {L : Type*} [Lattice L] [BoundedOrder L] {r : L → ℝ}

/-- Ascending sequences have a least upper bound whose rank is the limit. -/
def Ascending (r : L → ℝ) : Prop :=
  ∀ f : ℕ → L, Monotone f → ∃ a, IsLUB (range f) a ∧
    Tendsto (fun n => r (f n)) atTop (𝓝 (r a))

/-- Descending sequences have a greatest lower bound whose rank is the limit. -/
def Descending (r : L → ℝ) : Prop :=
  ∀ f : ℕ → L, Antitone f → ∃ a, IsGLB (range f) a ∧
    Tendsto (fun n => r (f n)) atTop (𝓝 (r a))

/-- A monotone sequence inside a directed family realizes its full rank supremum.
Boundedness of the rank already follows from monotonicity and the top element. -/
theorem directedSequence (strict : StrictMono r) (up : Ascending r) {s : Set L}
    (ne : s.Nonempty) (hd : DirectedOn (· ≤ ·) s) :
    ∃ f : ℕ → L, Monotone f ∧ (∀ n, f n ∈ s) ∧ ∃ a,
      IsLUB (range f) a ∧ IsLUB s a ∧ IsLUB (r '' s) (r a) ∧
      Tendsto (fun n => r (f n)) atTop (𝓝 (r a)) := by
  have bd : BddAbove (r '' s) := ⟨r ⊤, by
    rintro _ ⟨x, _, rfl⟩
    exact strict.monotone le_top⟩
  obtain ⟨v, _, lim, mem⟩ := exists_seq_tendsto_sSup (ne.image r) bd
  choose u hu using (show ∀ n, ∃ x : s, r x = v n from fun n => by
    obtain ⟨x, hx, eq⟩ := mem n
    exact ⟨⟨x, hx⟩, eq⟩)
  choose step left right using hd.directed_val
  let g : ℕ → s := Nat.rec (u 0) fun n x => step x (u (n+1))
  let f : ℕ → L := fun n => (g n).val
  have mono : Monotone f := monotone_nat_of_le_succ fun n => left (g n) (u (n+1))
  have low (n : ℕ) : v n ≤ r (f n) := by
    rw [← hu n]
    apply strict.monotone
    cases n with
    | zero => exact le_rfl
    | succ n => exact right (g n) (u (n+1))
  obtain ⟨a, lub, tend⟩ := up f mono
  have ranks : IsLUB (r '' s) (r a) := by
    have high (n : ℕ) : r (f n) ≤ sSup (r '' s) :=
      le_csSup bd (mem_image_of_mem _ (g n).property)
    have eq : r a = sSup (r '' s) := tendsto_nhds_unique tend
      (tendsto_of_tendsto_of_tendsto_of_le_of_le lim tendsto_const_nhds low high)
    rw [eq]
    exact isLUB_csSup (ne.image r) bd
  refine ⟨f, mono, fun n => (g n).property, a, lub, ⟨?_, ?_⟩, ranks, tend⟩
  · intro x hx
    obtain ⟨b, blub, flim⟩ := up (fun n => f n ⊔ x) (fun _ _ h => sup_le_sup (mono h) le_rfl)
    have sub : a ≤ b := lub.2 (by
      rintro _ ⟨n, rfl⟩
      exact le_sup_left.trans (blub.1 (mem_range_self n)))
    have bound : r b ≤ r a := by
      refine le_of_tendsto flim (Eventually.of_forall fun n => ?_)
      obtain ⟨z, hz, l, h⟩ := hd _ (g n).property x hx
      exact (strict.monotone (sup_le l h)).trans (ranks.1 (mem_image_of_mem _ hz))
    have eq : a = b := sub.eq_of_not_lt fun h => (strict h).not_ge bound
    exact (le_sup_right.trans (blub.1 (mem_range_self 0))).trans eq.ge
  · intro y hy
    exact lub.2 (by rintro _ ⟨n, rfl⟩; exact hy (g n).property)


/-- The rank of a directed supremum is the supremum of ranks. -/
theorem directedLUB (strict : StrictMono r) (up : Ascending r) {s : Set L}
    (ne : s.Nonempty) (hd : DirectedOn (· ≤ ·) s) :
    ∃ a, IsLUB s a ∧ IsLUB (r '' s) (r a) := by
  obtain ⟨_, _, _, a, _, lub, h, _⟩ := directedSequence strict up ne hd
  exact ⟨a, lub, h⟩

omit [BoundedOrder L] in
private theorem strictDual (strict : StrictMono r) :
    StrictMono (fun x : Lᵒᵈ => -r (OrderDual.ofDual x)) :=
  fun _ _ lt => neg_lt_neg (strict lt)

omit [BoundedOrder L] in
private theorem ascendingDual (down : Descending r) :
    Ascending (fun x : Lᵒᵈ => -r (OrderDual.ofDual x)) := by
  intro f hf
  obtain ⟨a, glb, lim⟩ := down (fun n => OrderDual.ofDual (f n)) (fun _ _ h => hf h)
  exact ⟨OrderDual.toDual a, glb.dual, lim.neg⟩

/-- The rank of a filtered infimum is the infimum of ranks. -/
theorem directedGLB (strict : StrictMono r) (down : Descending r) {s : Set L}
    (ne : s.Nonempty) (hd : DirectedOn (· ≥ ·) s) :
    ∃ a, IsGLB s a ∧ IsGLB (r '' s) (r a) := by
  obtain ⟨a, glb, h⟩ := directedLUB (strictDual strict) (ascendingDual down)
    (s := OrderDual.ofDual ⁻¹' s) ne hd
  refine ⟨OrderDual.ofDual a, glb, ⟨?_, ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact strict.monotone (glb.1 hx)
  · intro y hy
    refine neg_le_neg_iff.mp (h.2 ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact neg_le_neg (hy (mem_image_of_mem _ hx))

/-- Each arbitrary join is reached by a sequence of finite subjoins.
The empty set is included, via the empty finite join. -/
theorem finiteSubjoins (strict : StrictMono r) (up : Ascending r) (s : Set L) :
    ∃ u : ℕ → Finset s, Monotone (fun n => (u n).sup Subtype.val) ∧
      ∃ a, IsLUB s a ∧ IsLUB (range fun n => (u n).sup Subtype.val) a ∧
        Tendsto (fun n => r ((u n).sup Subtype.val)) atTop (𝓝 (r a)) := by
  classical
  let F : Finset s → L := fun t => t.sup Subtype.val
  have mono : Monotone F := fun _ _ h => Finset.sup_mono h
  obtain ⟨f, hf, mem, a, fa, lub, _, lim⟩ := directedSequence strict up
    (range_nonempty F) mono.directed_le.directedOn_range
  have sa : IsLUB s a := by
    constructor
    · intro x hx
      let y : s := ⟨x, hx⟩
      have le : y.val ≤ F {y} := Finset.le_sup (Finset.mem_singleton_self y)
      exact le.trans (lub.1 (mem_range_self {y}))
    · intro b hb
      apply lub.2
      rintro _ ⟨t, rfl⟩
      exact Finset.sup_le fun x _ => hb x.property
  choose u hu using mem
  have eq : f = (fun n => (u n).sup Subtype.val) := funext fun n => (hu n).symm
  rw [eq] at hf fa lim
  exact ⟨u, hf, a, sa, fa, lim⟩

theorem existsLUB (strict : StrictMono r) (up : Ascending r) (s : Set L) :
    ∃ a, IsLUB s a := by
  obtain ⟨_, _, a, lub, _⟩ := finiteSubjoins strict up s
  exact ⟨a, lub⟩

theorem existsGLB (strict : StrictMono r) (down : Descending r) (s : Set L) :
    ∃ a, IsGLB s a := by
  obtain ⟨a, glb⟩ := existsLUB (strictDual strict) (ascendingDual down) (OrderDual.ofDual ⁻¹' s)
  exact ⟨OrderDual.ofDual a, glb⟩

/-- Preserve the given binary lattice operations and the given bounds
definitionally when supplying all suprema and infima. -/
def complete (strict : StrictMono r) (up : Ascending r) (down : Descending r) :
    CompleteLattice L where
  __ := ‹Lattice L›
  __ := ‹BoundedOrder L›
  sSup s := (existsLUB strict up s).choose
  le_sSup s _ h := (existsLUB strict up s).choose_spec.1 h
  sSup_le s _ h := (existsLUB strict up s).choose_spec.2 (fun {_} hx => h _ hx)
  sInf s := (existsGLB strict down s).choose
  sInf_le s _ h := (existsGLB strict down s).choose_spec.1 h
  le_sInf s _ h := (existsGLB strict down s).choose_spec.2 (fun {_} hx => h _ hx)

end

section
variable {L : Type*} [CompleteLattice L] {r : L → ℝ}

theorem rank_sSup (strict : StrictMono r) (up : Ascending r) {s : Set L}
    (ne : s.Nonempty) (hd : DirectedOn (· ≤ ·) s) :
    IsLUB (r '' s) (r (sSup s)) := by
  obtain ⟨a, h, hr⟩ := directedLUB strict up ne hd
  rwa [← h.unique (isLUB_sSup s)]

theorem rank_sInf (strict : StrictMono r) (down : Descending r) {s : Set L}
    (ne : s.Nonempty) (hd : DirectedOn (· ≥ ·) s) :
    IsGLB (r '' s) (r (sInf s)) := by
  obtain ⟨a, h, hr⟩ := directedGLB strict down ne hd
  rwa [← h.unique (isGLB_sInf s)]

variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] {f : ι → L}

/-- Convergence along every increasing net, with no countability restriction. -/
theorem tendsto_iSup (strict : StrictMono r) (up : Ascending r) (hf : Monotone f) :
    Tendsto (fun i => r (f i)) atTop (𝓝 (r (⨆ i, f i))) := by
  apply tendsto_atTop_isLUB (strict.monotone.comp hf)
  simpa only [Set.range_comp, iSup] using
    rank_sSup strict up (range_nonempty f) hf.directed_le.directedOn_range

/-- Convergence along every decreasing net. -/
theorem tendsto_iInf (strict : StrictMono r) (down : Descending r) (hf : Antitone f) :
    Tendsto (fun i => r (f i)) atTop (𝓝 (r (⨅ i, f i))) := by
  apply tendsto_atTop_isGLB (strict.monotone.comp_antitone hf)
  simpa only [Set.range_comp, iInf] using
    rank_sInf strict down (range_nonempty f) hf.directed_ge.directedOn_range

end
end Graviterra.RankDirected

#print axioms Graviterra.RankDirected.directedSequence
#print axioms Graviterra.RankDirected.finiteSubjoins
#print axioms Graviterra.RankDirected.complete
#print axioms Graviterra.RankDirected.rank_sSup
#print axioms Graviterra.RankDirected.rank_sInf
#print axioms Graviterra.RankDirected.tendsto_iSup
#print axioms Graviterra.RankDirected.tendsto_iInf
