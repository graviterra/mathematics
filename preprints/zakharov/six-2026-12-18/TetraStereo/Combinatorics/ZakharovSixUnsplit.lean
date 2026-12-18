import TetraStereo.Combinatorics.ZakharovSixPromote
import TetraStereo.Combinatorics.ZakharovSixSpan

/-!
# Promoting rational readings while preserving the absence of binary readings

A nonzero covector and the remaining height coordinates together form a linear
isomorphism. Thus every linear test on the new array pulls back, up to a
constant, to a test on the old array, and only the zero test pulls back to zero.
-/

noncomputable section
namespace Zakharov.Six

variable {n h k d : ℕ} {K : Type} [Field K] [CharZero K]

/-- Every nonzero joint linear reading takes at least three values. -/
def Unsplit (X : Fin n → Fin h → ℚ) (Y : Fin n → Fin k → K) : Prop :=
  ∀ (a : (Fin h → ℚ) →ₗ[ℚ] K) (g : Module.Dual K (Fin k → K)) (v w : K),
    (∀ i, a (X i) + g (Y i) = v ∨ a (X i) + g (Y i) = w) → a = 0 ∧ g = 0

variable {X : Fin n → Fin h → ℚ} {Y : Fin n → Fin (d+1) → K}
variable {g : Module.Dual K (Fin (d+1) → K)}
variable {P : (Fin (d+1) → K) →ₗ[K] (Fin d → K)}
variable {Q : (Fin d → K) →ₗ[K] (Fin (d+1) → K)}

omit [CharZero K] in
private theorem joint_surjective (hQ : ∀ y, g y = 0 → Q (P y) = y) :
    Function.Surjective (g.prod P) := by
  have hd : Module.finrank K (Fin (d+1) → K) =
      Module.finrank K (K × (Fin d → K)) := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_fin, Fintype.card_fin, add_comm]
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp
  intro y z h
  have hg : g y = g z := congrArg Prod.fst h
  have hp : P y = P z := congrArg Prod.snd h
  have he := hQ (y-z) (by rw [map_sub, hg, sub_self])
  rw [map_sub, hp, sub_self, map_zero] at he
  exact sub_eq_zero.mp he.symm

/-- A projected linear test is the sum of its restriction to the old
coordinates and a scalar multiple of the promoted coordinate. -/
private theorem split_test (A : (Fin (h+1) → ℚ) →ₗ[ℚ] K) :
    ∃ (b : K) (a : (Fin h → ℚ) →ₗ[ℚ] K),
      ∀ (t : ℚ) (x : Fin h → ℚ), A (Fin.cons t x) = b * (t : K) + a x := by
  let E := Fin.consLinearEquiv ℚ (fun _ : Fin (h+1) => ℚ)
  let L := A.comp E.toLinearMap
  refine ⟨L (1,0), L.comp (LinearMap.inr ℚ ℚ (Fin h → ℚ)), fun t x => ?_⟩
  change L (t,x) = L (1,0) * (t : K) + L (0,x)
  have hs : (t,x) = t • ((1 : ℚ), (0 : Fin h → ℚ)) + (0,x) := by simp
  rw [hs, map_add, map_smul, Rat.smul_def, mul_comm]

/-- Pull a putative binary test on the new array back to the old one.
The affine constant merely translates its two possible values. -/
theorem Unsplit.promoted (us : Unsplit X Y)
    {r : Fin n → ℚ} {c : K} {a : (Fin h → ℚ) →ₗ[ℚ] K}
    (hr : ∀ i, (r i : K) = c + a (X i) + g (Y i))
    (hQ : ∀ y, g y = 0 → Q (P y) = y) :
    Unsplit (augmented X r) (P ∘ Y) := by
  intro A f v w ht
  obtain ⟨b, B, hB⟩ := split_test A
  have hu' := us (b • a + B) (b • g + f.comp P) (v - b*c) (w - b*c)
  have hu : b • a + B = 0 ∧ b • g + f.comp P = 0 := by
    apply hu'
    intro i
    have hi := ht i
    simp only [augmented, hB, hr, Function.comp_apply] at hi
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply]
    rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq]
    have eq : b * a (X i) + B (X i) + (b * g (Y i) + f (P (Y i))) + b*c =
        b * (c + a (X i) + g (Y i)) + B (X i) + f (P (Y i)) := by ring
    rw [eq]
    exact hi
  have vanish (s : K) (z : Fin d → K) : b*s + f z = 0 := by
    obtain ⟨y, hy⟩ := joint_surjective hQ (s,z)
    have hs : g y = s := congrArg Prod.fst hy
    have hz : P y = z := congrArg Prod.snd hy
    rw [← hs, ← hz]
    exact LinearMap.congr_fun hu.2 y
  have hb : b = 0 := by simpa using vanish 1 0
  have hz : B = 0 := by simpa [hb] using hu.1
  constructor
  · apply LinearMap.ext
    intro z
    obtain ⟨⟨t,x⟩, rfl⟩ := (Fin.consLinearEquiv ℚ
      (fun _ : Fin (h+1) => ℚ)).surjective z
    change A (Fin.cons t x) = 0
    rw [hB, hb, hz, zero_mul, LinearMap.zero_apply, zero_add]
  · exact LinearMap.ext fun z => by simpa using vanish 0 z

/-- Keep the explicit choice of projection P when transporting local
comparison tests, so that the same coordinates can be used for both claims. -/
private theorem admissible_project (adm : Admissible X Y)
    {r : Fin n → ℚ} {c : K} {a : (Fin h → ℚ) →ₗ[ℚ] K}
    (hr : ∀ i, (r i : K) = c + a (X i) + g (Y i))
    (hQ : ∀ y, g y = 0 → Q (P y) = y) :
    Admissible (augmented X r) (P ∘ Y) := by
  have recover {s : Finset (Fin n)} {e : Fin n → ℚ} (he : OnBase (augmented X r) s e) :
      Q (weight (P ∘ Y) e) = weight Y e := by
    rw [weight_linear]
    apply hQ
    rw [eval_affine (fun i _ => hr i) (augmented_base he),
      (augmented_weight he.2.2).2, Rat.cast_zero]
  apply Local.admissible
  intro w hw
  have hd := delta_base w _ hw
  obtain ⟨f, hf, hn⟩ := adm.localTest w (augmented_base hd).2.2
  refine ⟨f.comp Q, fun e he => ?_, ?_⟩
  · rw [LinearMap.comp_apply, recover he]
    exact hf e (augmented_base he)
  · rw [LinearMap.comp_apply, recover hd]
    exact hn

/-- Promote one global rational reading preserving the total dimension,
admissibility, and the absence of binary readings. -/
theorem promote_unsplit (adm : Admissible X Y) (us : Unsplit X Y) (nf : ¬ Full X Y) :
    ∃ X' : Fin n → Fin (h+1) → ℚ, ∃ Y' : Fin n → Fin d → K,
      Admissible X' Y' ∧ Unsplit X' Y' := by
  unfold Full at nf
  push_neg at nf
  obtain ⟨g, hr, hg⟩ := nf
  have hh (e) (he : OnBase X Finset.univ e) :
      ∃ q : ℚ, combine (g ∘ Y) e = (q : K) := by
    obtain ⟨q, hq⟩ := hr e he
    refine ⟨q, ?_⟩
    change (g.restrictScalars ℚ) (weight Y e) = (q : K) at hq
    simpa only [combine_apply, weight_eq_sum, map_sum, map_smul,
      LinearMap.restrictScalars_apply, Function.comp_apply] using hq
  obtain ⟨C, hc⟩ := correction hh
  choose r hrow using fun i => hc i (Finset.mem_univ i)
  let a := -(C.comp (LinearMap.inr ℚ ℚ (Fin h → ℚ)))
  have ha (i) : (r i : K) = -C (1,0) + a (X i) + g (Y i) := by
    have he : C (1, X i) = C (1,0) + C (0,X i) := by rw [← map_add]; simp
    rw [← hrow i, he]
    change g (Y i) - _ = -C (1,0) + -C (0,X i) + _
    ring
  obtain ⟨P, Q, hQ⟩ := kernel_coordinates g hg
  exact ⟨augmented X r, P ∘ Y, admissible_project adm ha hQ, us.promoted ha hQ⟩

/-- The criterion at the start of promotion has no projected coordinates. -/
theorem Unsplit.initial {Z : Fin n → Fin k → K}
    (hu : ∀ (f : Module.Dual K (Fin k → K)) (v w : K),
      (∀ i, f (Z i) = v ∨ f (Z i) = w) → f = 0) :
    Unsplit (fun _ : Fin n => (0 : Fin 0 → ℚ)) Z := by
  intro A f v w ht
  refine ⟨LinearMap.ext fun x => ?_, hu f v w ?_⟩
  · have hx : x = 0 := funext fun i => Fin.elim0 i
    rw [hx, map_zero, LinearMap.zero_apply]
  · simpa only [map_zero, zero_add] using ht

/-- A projected affine dependence of the rows would give a constant linear
reading. Thus the projected differences already span their ambient space. -/
theorem Unsplit.spans {Z : Fin n → Fin k → K} (us : Unsplit X Z) : Spans X := by
  intro x
  let M := (combine (fun _ : Fin n => (1 : ℚ))).prod (combine X)
  have hm : (0,x) ∈ LinearMap.range M := by
    by_contra hn
    obtain ⟨f, hf, hv⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
    have hz (i : Fin n) : f (1, X i) = 0 := by
      rw [← Submodule.mem_bot ℚ, ← hv]
      refine ⟨_, ⟨Pi.single i 1, ?_⟩, rfl⟩
      simp only [M, LinearMap.prod_apply, Pi.prod, combine_single]
    let A := (Algebra.linearMap ℚ K).comp (f.comp (LinearMap.inr ℚ ℚ (Fin h → ℚ)))
    have ha : A = 0 := by
      apply (us A 0 (-(f (1,0) : K)) 0 ?_).1
      intro i
      left
      have hi : f (0,X i) + f (1,0) = 0 := by rw [← map_add]; simpa using hz i
      rw [LinearMap.zero_apply, add_zero]
      change (algebraMap ℚ K) (f (0,X i)) = _
      rw [eq_neg_of_add_eq_zero_left hi, map_neg]
      simp
    apply hf
    have ht : algebraMap ℚ K (f (0,x)) = 0 := LinearMap.congr_fun ha x
    exact (algebraMap ℚ K).injective (by simpa using ht)
  obtain ⟨e, he⟩ := hm
  refine ⟨e, ?_, ?_⟩
  · simpa [M, combine_apply] using congrArg Prod.fst he
  · rw [weight_eq_sum]
    exact congrArg Prod.snd he

end Zakharov.Six
