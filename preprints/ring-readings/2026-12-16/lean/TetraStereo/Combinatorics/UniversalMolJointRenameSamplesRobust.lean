import TetraStereo.Combinatorics.UniversalMolJointRenameSamplesStability

/-!
# One pair of relabellings accounts for all feature errors

Any subset of more than the collision budget many mutually close
readings forces one global alignment. The minimizing permutations can
differ among the individual readings.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename.Sweep
open HexagonStrip

variable {n m : ℕ} (G : Scheme n) (base : Fin m → ℝ) (p q : Fin n → V)

theorem stable (inj : Function.Injective base)
    {s : Finset (Fin m)} (many : budget G < s.card)
    {r : ℝ} (hr : 0 ≤ r)
    (close : ∀ i ∈ s, |panel G base p i - panel G base q i| ≤ r) :
    ∃ g ∈ G.moves, ∃ h ∈ G.moves,
      ‖values (p ∘ g) - values (q ∘ h)‖ ≤ gain base n * r := by
  let I := G.moves.toFinset ×ˢ G.moves.toFinset
  let hit := fun z : (Fin n → Fin n) × (Fin n → Fin n) =>
    s.filter fun i => |curve (base i) (p ∘ z.1) - curve (base i) (q ∘ z.2)| ≤ r
  have sub : s ⊆ I.biUnion hit := by
    intro i hi
    obtain ⟨g,hg,u⟩ := attained G (base i) p
    obtain ⟨h,hh,v⟩ := attained G (base i) q
    apply Finset.mem_biUnion.mpr
    refine ⟨(g,h),Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hg,List.mem_toFinset.mpr hh⟩,
      Finset.mem_filter.mpr ⟨hi,?_⟩⟩
    change |curve (base i) (p ∘ g) - curve (base i) (q ∘ h)| ≤ r
    rw [← u,← v]
    exact close i hi
  have big : ∃ z ∈ I, (labels n).length - 1 < (hit z).card := by
    by_contra! small
    have le := (Finset.card_le_card sub).trans (Finset.card_biUnion_le_card_mul I hit _ small)
    rw [budget,sq] at many
    rw [show I.card = G.moves.toFinset.card * G.moves.toFinset.card from Finset.card_product _ _] at le
    exact many.not_ge le
  obtain ⟨⟨g,h⟩,mem,size⟩ := big
  obtain ⟨hg,hh⟩ := Finset.mem_product.mp mem
  exact ⟨g,List.mem_toFinset.mp hg,h,List.mem_toFinset.mp hh,
    interpolate base inj _ size _ _ hr (fun i hi => (Finset.mem_filter.mp hi).2)⟩

theorem aligned (inj : Function.Injective base)
    {s : Finset (Fin m)} (many : budget G < s.card)
    {r : ℝ} (hr : 0 ≤ r)
    (close : ∀ i ∈ s, |panel G base p i - panel G base q i| ≤ r) :
    ∃ h ∈ G.moves, ∀ j, |values p j - values (q ∘ h) j| ≤ gain base n * r := by
  obtain ⟨g,hg,h,hh,d⟩ := stable G base p q inj many hr close
  obtain ⟨k,hk,gk,_⟩ := G.inverse hg
  refine ⟨h ∘ k,G.comp hh hk,fun j => ?_⟩
  have bound := (norm_le_pi_norm (values (p ∘ g) - values (q ∘ h)) (act k j)).trans d
  rw [Pi.sub_apply,act_values,act_values,Function.comp_assoc,gk,Function.comp_id,
    Real.norm_eq_abs] at bound
  exact bound

/-- Every non-erased coordinate outside a bounded set of arbitrary
replacements is within r of the received value. -/
def Near (erased : Finset (Fin m)) (errors : ℕ) (r : ℝ) (received : Fin m → ℝ)
    (p : Fin n → V) : Prop :=
  ∃ bad : Finset (Fin m), bad.card ≤ errors ∧
    ∀ i ∉ erased, i ∉ bad → |panel G base p i - received i| ≤ r

theorem noisy_correction (inj : Function.Injective base)
    {erased : Finset (Fin m)} {errors : ℕ} {received : Fin m → ℝ}
    {r : ℝ} (hr : 0 ≤ r) (enough : budget G + erased.card + 2 * errors < m)
    (sent : Near G base erased errors r received p)
    (fit : Near G base erased errors r received q) :
    ∃ h ∈ G.moves, ∀ j, |values p j - values (q ∘ h) j| ≤ gain base n * (2*r) := by
  obtain ⟨a,ha,good⟩ := sent
  obtain ⟨b,hb,other⟩ := fit
  let s := Finset.univ \ (erased ∪ a ∪ b)
  have many : budget G < s.card := by
    have u := Finset.card_union_le erased a
    have v := Finset.card_union_le (erased ∪ a) b
    rw [show s = Finset.univ \ (erased ∪ a ∪ b) from rfl,
      Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  apply aligned G base p q inj many (by positivity : 0 ≤ 2*r)
  intro i hi
  have avoid := (Finset.mem_sdiff.mp hi).2
  simp only [Finset.mem_union,not_or] at avoid
  have x := abs_le.mp (good i avoid.1.1 avoid.1.2)
  have y := abs_le.mp (other i avoid.1.1 avoid.2)
  rw [abs_le]
  constructor <;> linarith only [x.1,x.2,y.1,y.2]

assert_kernel_only stable
assert_kernel_only aligned
assert_kernel_only noisy_correction

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename.Sweep
