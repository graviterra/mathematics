import TetraStereo.Combinatorics.ShortLastSpatial

/-! # The only possible terminal ranks and spatial charts in a size discrepancy -/
namespace Zakharov.Last
open Short EmptySimplexPacking Ten

variable {n p t : ℕ} {K : Type} [Field K]

/-- The rank is counted modulo constants. The projected alternative
in rank three satisfies the same numerical inequality as rank two. -/
def Profile (n t : ℕ) : Prop :=
  (t = 2 ∧ 2*n ≤ 3*L 4 + 27) ∨
  (t = 3 ∧ (2*n ≤ 3*L 4 + 27 ∨
    ∃ b : Fin 3 → Row (Fin n), Full b ∧ Flats b ∧ Covered (fun i l => b l i)))

theorem Profile.window (h : Profile n t) (hd : 2 * L 4 < n) (hn : 42 < n) :
    (t = 2 ∨ t = 3) ∧ 3*n ≤ 62 + 4*L 4 ∧
    (n ≤ 51 ∨ ∃ b : Fin 3 → Row (Fin n),
      Full b ∧ Flats b ∧ Fits (fun i l => b l i) model7) := by
  rcases h with ⟨ht,h⟩|⟨ht,h|⟨b,hb,hg,hc⟩⟩
  · exact ⟨.inl ht,by omega,.inl (by omega)⟩
  · exact ⟨.inr ht,by omega,.inl (by omega)⟩
  · refine ⟨.inr ht,(spatial_bound hg hc hd hn).1,?_⟩
    rcases spatial_window hg hc hd hn with ⟨_,h⟩|⟨fit,_⟩|⟨_,h⟩
    · exact .inl (by omega)
    · exact .inr ⟨b,hb,hg,fit⟩
    · exact .inl (by omega)

/-- An untransferable configuration cannot have *any* bounded frame.
All its terminal roots satisfy the same restrictions. -/
def Narrow (X : Fin n → Fin 5 → K) : Prop :=
  ¬ HasFrame X ∧ (∃ t ≤ 5, ∃ A : Matrix (Fin (t+1)) (Fin n) ℤ, Root X A) ∧
    ∀ t ≤ 5, ∀ A : Matrix (Fin (t+1)) (Fin n) ℤ, Root X A → Profile n t

theorem Narrow.profile {X : Fin n → Fin 5 → K} (h : Narrow X) : ∃ t, Profile n t := by
  obtain ⟨t,ht,A,ha⟩ := h.2.1
  exact ⟨t,h.2.2 t ht A ha⟩

theorem profile_prime [Fact p.Prime] (hp : 2^1048576 < p) (hn : 42 < n) (hd : 2 * L 4 < n)
    {X : Fin n → Fin 5 → ZMod p} (hX : Hollow p X)
    {A : Matrix (Fin (t+1)) (Fin n) ℤ} (h : Root X A) (ht : t < 4) :
    Profile n t := by
  have d4 := four hp
  have d3 := three hp
  have many : 2 * weak p 4 < n := d4 ▸ hd
  have lo : 2 ≤ t := by
    by_contra! hle
    exact many.not_ge (small_line_prime (d:=4) hp hX h.1 h.2.1 h.2.2 (Nat.le_of_lt_succ hle))
  rcases (show t = 2 ∨ t = 3 by omega) with rfl|rfl
  · have le := plane_count_prime (d:=3) hp hX h.1 h.2.1 h.2.2 le_rfl many (by rw [d3]; exact lt_trans (by decide) hn)
    change 2*n ≤ 3*weak p 4 + 3*weak p 3 at le
    rw [d4,d3] at le
    exact .inl ⟨rfl,le⟩
  · exact .inr ⟨rfl,spatial_alternatives hp hn hd hX h⟩

theorem profile_rational (hn : 42 < n) (hd : 2 * L 4 < n)
    {X : Configuration (Fin n) 5} (hX : UnitConfig X)
    {A : Matrix (Fin (t+1)) (Fin n) ℤ} (h : Root (fun i j => (X i j : ℚ)) A)
    (ht : t < 4) : Profile n t := by
  obtain ⟨q,hq,pr,Y,hY,h'⟩ := h.specialize (2^1048576) hX
  exact profile_prime hq hn hd hY h' ht

variable [Fact p.Prime]

theorem up [Nontrivial (Fin n)] (hp : 2^1048576 < p) (hn : L 5 < n)
    {X : Fin n → Fin 5 → ZMod p} (hX : Hollow p X) : Narrow X := by
  have hi := ((wSizes_iff Fact.out).mp ⟨X,hX⟩).trans (MomentFive.weak_bound_five Fact.out)
  have no : ¬ HasFrame X := fun hf => hn.not_ge (to_lattice (d:=4) le_rfl hi hp hX hf)
  refine ⟨no,prime_root (d:=4) le_rfl hi hp hX,fun t hle A h => ?_⟩
  exact profile_prime hp (edel.trans_lt hn) ((dimension_step 4).trans_lt hn) hX h
    (lt_of_not_ge fun ht => no (h.frameP le_rfl hp hle ht))

theorem down [Nontrivial (Fin n)] (hp : 2^1048576 < p) (hn : weak p 5 < n)
    {X : Configuration (Fin n) 5} (hX : UnitConfig X) : Narrow (fun i j => (X i j : ℚ)) := by
  have hi := (lSizes_iff.mp ⟨X,hX⟩).trans MomentFive.lattice_bound_five
  have no : ¬ HasFrame (fun i j => (X i j : ℚ)) :=
    fun hf => hn.not_ge (to_prime (d:=4) le_rfl hi hp hX hf)
  have lo := (five_lower hp).trans_lt hn
  refine ⟨no,rational_root hi hX,fun t _ A h => ?_⟩
  exact profile_rational (lt_of_le_of_lt (le_max_left _ _) lo)
    (lt_of_le_of_lt (le_max_right _ _) lo) hX h (lt_of_not_ge fun ht => no (h.frameQ le_rfl ht))

assert_kernel_only Profile.window
assert_kernel_only up
assert_kernel_only down
end Zakharov.Last
