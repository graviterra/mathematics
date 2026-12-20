import TetraStereo.Combinatorics.LossGridReading

/-! # Transport signed schedules to an arbitrary bit placement

The indicated bits specify the positive half partitions. For negative
matchings we also use preservation of agreement outside the block,
exactly the second condition on each send map of a placement.
-/
namespace Graviterra.LossGrid
open CubeAdapt Fintype Radix FrameRoute GridMetric SignedSelection
  RankForcing RankForcing.Table SignedOrbit
noncomputable section
variable {S : SignedSelection.Rules} (h : Output S)
local notation "E" => realized S

section Bits
variable {ι : Type} [Fintype ι] (u v : ι ↪ ℕ) (g : Perm)
  (e : ∀ x i, g.val x (v i) = x (u i))
  (rest : ∀ x y, SignedSelection.outside (Finset.univ.map u) x y ↔
    SignedSelection.outside (Finset.univ.map v) (g.val x) (g.val y))

private lemma matching_iff (x y : World) (i : ι) :
    (matching (u i)).r x y ↔ SignedSelection.outside (Finset.univ.map u) x y ∧
      ∀ j, j ≠ i → x (u j) = y (u j) := by
  constructor
  · intro a
    refine ⟨fun k hk => a k ?_,fun j hj => a _ (u.injective.ne hj)⟩
    exact fun z => hk (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,z.symm⟩)
  rintro ⟨a,b⟩ k hk
  by_cases z : k ∈ Finset.univ.map u
  · obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp z
    exact b j (fun t => hk (congrArg u t))
  exact a k z

include e rest

theorem reroute_mark (i : ι) (s : Bool) (r : ℚ) :
    rename g (mark (u i) s r) = mark (v i) s r := by
  refine Label.ext rfl rfl (Setoid.ext fun x y => ?_)
  obtain ⟨x,rfl⟩ := g.val.surjective x
  obtain ⟨y,rfl⟩ := g.val.surjective y
  rw [rename_rel]
  cases s
  · change (matching (u i)).r x y ↔ (matching (v i)).r (g.val x) (g.val y)
    simp only [matching_iff,rest,e]
  change x (u i) = y (u i) ↔ g.val x (v i) = g.val y (v i)
  rw [e,e]

theorem reroute_lift (p : Equiv.Perm (BorrowedBit.Bits ι)) :
    g * lifted u p = lifted v p * g := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  change g.val ((lifted u p).val x) = (lifted v p).val (g.val x)
  funext j
  by_cases z : ∃ i, v i = j
  · obtain ⟨i,rfl⟩ := z
    rw [e,lifted_at,lifted_at,show g.val x ∘ v = x ∘ u from funext (e x)]
  rw [lifted_out _ _ _ (not_exists.mp z)]
  have d : SignedSelection.outside (Finset.univ.map u) ((lifted u p).val x) x :=
    (lift_scope u p).1.outside x
  exact (rest _ _).mp d j (fun hj =>
    let ⟨i,_,z'⟩ := Finset.mem_map.mp hj
    z ⟨i,z'⟩)

theorem reroute_sum (l : List ι) (x : ι → ℝ) :
    relabel h g (linear h u l x) = linear h v l x := by
  let σ : Term.rankPermutations S := ⟨rename g,h.action _⟩
  have component_eq (i : ι) :
      relabel h g (component h (u i) (x i)) = component h (v i) (x i) := by
    have d (s : Bool) (c : ℝ) (hc : 0 ≤ c) :
        relabel h g (scale (E) c (wire h 1 (u i) s)) = scale (E) c (wire h 1 (v i) s) :=
      ((rigid σ).scale c hc _).trans (congrArg (scale (E) c)
        (relabel_bit h g (reroute_mark u v g e rest i s 0)))
    rcases le_total 0 (x i) with p|p
    · rw [component_pos _ _ p,component_pos _ _ p]
      exact d true _ p
    rw [component_nonpos _ _ p,component_nonpos _ _ p]
    exact d false _ (neg_nonneg.mpr p)
  induction l with
  | nil => exact (rigid σ).zero
  | cons i l ih =>
    rw [linear_cons,linear_cons]
    unfold GridMetric.relabel at component_eq ih ⊢
    rw [act_add,component_eq,ih]

theorem reroute_schedule [DecidableEq ι] (p : Equiv.Perm (BorrowedBit.Bits ι)) (x : ι → ℝ) :
    relabel h g (schedule h u p x) = schedule h v p x := by
  unfold schedule mixed
  rw [← relabel_mul,reroute_lift u v g e rest,relabel_mul]
  exact congrArg (relabel h (lifted v p)) (reroute_sum h u v g e rest Finset.univ.toList x)
end Bits

variable {A : Type} [Fintype A] [Nonempty A] {P : ℝ → Setoid A}
    (c : Clock) (u v : ∀ k, Fin (c.width k (card A)) ↪ ℕ)

theorem reroute (p : Path P) (k : ℕ) (g : Perm)
    (e : ∀ x i, g.val x (v k i) = x (u k i))
    (rest : ∀ x y, SignedSelection.outside (Finset.univ.map (u k)) x y ↔
      SignedSelection.outside (Finset.univ.map (v k)) (g.val x) (g.val y)) :
    relabel h g ((sample h c u p).atStage k) = (sample h c v p).atStage k := by
  unfold sample
  rw [Code.exact_stage,Code.exact_stage]
  exact reroute_schedule h (u k) (v k) g e rest _ _

#print axioms reroute_mark
#print axioms reroute_lift
#print axioms reroute_sum
#print axioms reroute_schedule
#print axioms reroute
end
end Graviterra.LossGrid
