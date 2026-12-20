import TetraStereo.Combinatorics.TreeExtendMajority
import TetraStereo.Combinatorics.FrameRoutePaths
import TetraStereo.Combinatorics.SwitchingAutomatic

/-! # The induced partitions on a dense subset determine the path reading

A partial isomorphism can match two entirely different schedules. At every
sufficiently late stage it extends to a full isomorphism. The exact width
of every level is recovered from the restriction, with no separate control
of calendars, adapters, perturbations, or matching errors.
-/
namespace Graviterra.TreeExtend
open CubeAdapt CubeChart GridMetric SignedSelection RankForcing RankForcing.Table
  Replication Filter Topology FrameRoute
noncomputable section
variable {S : Rules} (h : Output S)
local notation "readout" => Passage.Series.reading (Passage.Family.series (Passage.universeOf h))

theorem value_equal {X : Type} [Finite X] {n : ℕ}
    (u : Fin n ↪ ℕ) (ref : X ≃ Word n) {P Q : ℝ → Setoid X}
    (p : CubeAdapt.Path P) (q : CubeAdapt.Path Q) (e : P = Q) :
    pathValue h u ref p = pathValue h u ref q := by
  subst Q
  rfl

theorem move_eq {X : Type} {P Q : ℝ → Setoid X} (d g : Equiv.Perm X)
    (m : ∀ t x y, (P t).r x y ↔ (Q t).r (d x) (d y)) :
    transport P (d.trans g) = transport Q g := by
  funext t
  apply Setoid.ext
  intro x y
  change (P t).r (d.symm (g.symm x)) (d.symm (g.symm y)) ↔ (Q t).r (g.symm x) (g.symm y)
  rw [m t,d.apply_symm_apply,d.apply_symm_apply]

variable {X : ℕ → Type} [∀ k, Fintype (X k)] {n : ℕ → ℕ} (B C : Paths X n)

theorem dense_equal (ref : B.ref = C.ref) (u : B.rows.u = C.rows.u)
    (K : ∀ k, Finset (X k))
    (dense : Tendsto (fun k => ((K k).card : ℝ) / Fintype.card (X k)) atTop (𝓝 1))
    (f g : ∀ k, Equiv.Perm (X k))
    (m : ∀ k t x, x ∈ K k → ∀ y, y ∈ K k →
      ((B.P k t).r x y ↔ (C.P k t).r (f k x) (f k y))) :
    readout (B.sample h (fun k => (f k).trans (g k))) = readout (C.sample h g) := by
  have size (k) : Nat.card (X k) = 2^(n k) :=
    (Nat.card_congr (B.ref k)).trans (cardWord _)
  have large : ∀ᶠ k in atTop, Nat.card (X k) < 2*(K k).card := by
    filter_upwards [dense.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with k hk
    have z : 0 < Fintype.card (X k) := by rw [← Nat.card_eq_fintype_card,size]; positivity
    have t := (lt_div_iff₀ (by exact_mod_cast z : (0:ℝ) < Fintype.card (X k))).mp hk
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast (show (Fintype.card (X k) : ℝ) < 2*(K k).card by linarith)
  have complete (k) : ∃ d : Equiv.Perm (X k), (∀ x ∈ K k, d x = f k x) ∧
      (Nat.card (X k) < 2*(K k).card → ∀ t x y,
        (B.P k t).r x y ↔ (C.P k t).r (d x) (d y)) := by
    by_cases e : Nat.card (X k) < 2*(K k).card
    · obtain ⟨d,v,w⟩ := path_pair (B.path k) (C.path k) (size k) e (f k) (m k)
      exact ⟨d,v,fun _ => w⟩
    exact ⟨f k,fun _ _ => rfl,fun l => (e l).elim⟩
  choose d agree keep using complete
  refine (B.same h (Switching.automatic h) K dense (fun k => (f k).trans (g k))
    (fun k => (d k).trans (g k))
    (fun k x hx => congrArg (g k) (agree k x hx).symm)).trans ?_
  apply (Passage.same_point _ _).mpr
  apply tendsto_const_nhds.congr'
  apply Eventually.filter_mono Passage.refines
  filter_upwards [large] with k hk
  rw [B.exact_stage,C.exact_stage,u,ref]
  have v := value_equal h (C.rows.u k) (C.ref k)
    (transport_path (B.path k) ((d k).trans (g k)))
    (transport_path (C.path k) (g k)) (move_eq _ _ (keep k hk))
  rw [v,sq_same]

theorem dense_same (ref : B.ref = C.ref) (u : B.rows.u = C.rows.u)
    (K : ∀ k, Finset (X k))
    (dense : Tendsto (fun k => ((K k).card : ℝ) / Fintype.card (X k)) atTop (𝓝 1))
    (g : ∀ k, Equiv.Perm (X k))
    (m : ∀ k t x, x ∈ K k → ∀ y, y ∈ K k →
      ((B.P k t).r x y ↔ (C.P k t).r x y)) :
    readout (B.sample h g) = readout (C.sample h g) := by
  simpa using dense_equal h B C ref u K dense (fun _ => Equiv.refl _) g m

#print axioms value_equal
#print axioms move_eq
#print axioms dense_equal
#print axioms dense_same
end
end Graviterra.TreeExtend
