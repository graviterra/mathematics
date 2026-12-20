import TetraStereo.Combinatorics.AlphabetJoint
import Mathlib.Tactic.FieldSimp

/-! Finite conditional entropy from actual fiber counts. A decoder with
at most J choices off an exceptional set costs log J plus the exceptional
fraction times (1 + log N), in nats. No error remains at zero exceptions. -/
namespace Graviterra.Alphabet
open Fintype Real Finset
open scoped Classical
noncomputable section
variable {A X Y J : Type} [Fintype A]

/-- Size of the observation cell containing a. -/
def mass (f : A → X) (a : A) : ℝ :=
  (Finset.univ.filter fun b => f b = f a).card

theorem one_mass (f : A → X) (a : A) : 1 ≤ mass f a := by
  unfold mass
  exact_mod_cast Nat.one_le_of_lt
    (Finset.card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩ :
      0 < (Finset.univ.filter fun b => f b = f a).card)

theorem mass_pos (f : A → X) (a : A) : 0 < mass f a :=
  lt_of_lt_of_le zero_lt_one (one_mass f a)

theorem mass_le (f : A → X) (a : A) : mass f a ≤ Fintype.card A := by
  unfold mass
  exact_mod_cast Finset.card_le_univ (Finset.univ.filter fun b => f b = f a)

def pair (f : A → X) (g : A → Y) (a : A) := (f a,g a)

/-- Shannon entropy and conditional entropy in nats for uniform inputs. -/
def entropy (f : A → X) : ℝ :=
  log (Fintype.card A) - (∑ a, log (mass f a)) / Fintype.card A

def conditional (f : A → X) (g : A → Y) : ℝ :=
  (∑ a, (log (mass g a) - log (mass (pair f g) a))) / Fintype.card A

def variation (f : A → X) (g : A → Y) : ℝ :=
  (conditional f g + conditional g f) / log 2

theorem chain (f : A → X) (g : A → Y) :
    conditional f g = entropy (pair f g) - entropy g := by
  rw [conditional,entropy,entropy,sum_sub_distrib,sub_div]; ring

theorem mass_le_of_refines (f : A → X) (g : A → Y) (r : ∀ a b, f a = f b → g a = g b)
    (a : A) : mass f a ≤ mass g a := by
  unfold mass
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro b hb
  exact mem_filter.mpr ⟨mem_univ _,r b a (mem_filter.mp hb).2⟩

theorem conditional_nonneg (f : A → X) (g : A → Y) : 0 ≤ conditional f g := by
  apply div_nonneg _ (by positivity)
  apply Finset.sum_nonneg
  intro a _
  apply sub_nonneg.mpr
  apply Real.log_le_log (mass_pos _ _)
  exact mass_le_of_refines _ _ (fun _ _ h => congrArg Prod.snd h) _

private theorem cellSum (S : Finset A) (f : A → X) (x : X) :
    ∑ a ∈ S, (if f a = x then (mass f a)⁻¹ else 0) ≤ 1 := by
  let B := Finset.univ.filter (fun a => f a = x)
  rw [← Finset.sum_filter]
  have eq : (∑ a ∈ S.filter (fun a => f a = x), (mass f a)⁻¹) =
      ∑ _a ∈ S.filter (fun a => f a = x), (B.card : ℝ)⁻¹ := by
    apply Finset.sum_congr rfl
    intro a ha
    unfold mass
    rw [(mem_filter.mp ha).2]
  rw [eq,Finset.sum_const,nsmul_eq_mul]
  have m : ((S.filter fun a => f a = x).card : ℝ) ≤ B.card := by
    apply Nat.cast_le.mpr
    exact card_le_card (filter_subset_filter _ (subset_univ _))
  refine (mul_le_mul_of_nonneg_right m (by positivity : 0 ≤ (B.card:ℝ)⁻¹)).trans ?_
  by_cases z : (B.card:ℝ) = 0
  · simp [z]
  · rw [mul_inv_cancel₀ z]

/-- Summing the ratio of cell sizes over the decodable part. -/
theorem sumRatios [Fintype J] (f : A → X) (g : A → Y) (S : Finset A)
    (decode : Y → J → X) (good : ∀ a ∈ S, ∃ j, f a = decode (g a) j) :
    ∑ a ∈ S, mass g a / mass (pair f g) a ≤
      (Fintype.card A : ℝ) * Fintype.card J := by
  let term := fun (a b : A) (j : J) =>
    if pair f g a = (decode (g b) j,g b) then (mass (pair f g) a)⁻¹ else 0
  calc
    _ ≤ ∑ a ∈ S, ∑ b, ∑ j, term a b j := by
      apply sum_le_sum
      intro a ha
      obtain ⟨j,hj⟩ := good a ha
      have eq : mass g a / mass (pair f g) a =
          ∑ b, if g b = g a then (mass (pair f g) a)⁻¹ else 0 := by
        rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv]
        rfl
      rw [eq]
      apply sum_le_sum
      intro b _
      have h : ∀ j ∈ (univ : Finset J), 0 ≤ term a b j := by
        intro k _
        dsimp [term]
        split
        · exact inv_nonneg.mpr (mass_pos _ _).le
        · exact le_rfl
      refine le_trans ?_ (single_le_sum h (mem_univ j))
      by_cases hb : g b = g a
      · rw [if_pos hb]
        exact (if_pos (show pair f g a = (decode (g b) j,g b) by rw [hb]; exact Prod.ext hj rfl)).symm.le
      · rw [if_neg hb]
        exact h j (mem_univ _)
    _ ≤ ∑ _ : A, ∑ _ : J, (1:ℝ) := by
      rw [sum_comm]
      apply sum_le_sum
      intro b _
      rw [sum_comm]
      apply sum_le_sum
      intro j _
      refine le_trans ?_ (cellSum S (pair f g) (decode (g b) j,g b))
      apply sum_le_sum
      intro a _
      dsimp only [term]
      by_cases h : pair f g a = (decode (g b) j,g b) <;> simp only [h, if_true, if_false, le_refl]
    _ = _ := by simp


def delta (S : Finset A) : ℝ :=
  ((Fintype.card A : ℝ) - S.card) / Fintype.card A

/-- A deterministic side channel of size J need only decode on S. -/
theorem decodeBound [Nonempty A] [Fintype J] [Nonempty J]
    (f : A → X) (g : A → Y) (S : Finset A)
    (decode : Y → J → X) (good : ∀ a ∈ S, ∃ j, f a = decode (g a) j) :
    conditional f g ≤ log (Fintype.card J) + delta S * (1 + log (Fintype.card A)) := by
  let t := fun a => log (mass g a) - log (mass (pair f g) a)
  let N := (Fintype.card A : ℝ)
  let L := (Fintype.card J : ℝ)
  have np : 0 < N := by unfold N; exact_mod_cast Fintype.card_pos (α := A)
  have lp : 0 < L := by unfold L; exact_mod_cast Fintype.card_pos (α := J)
  have core : ∑ a ∈ S, t a ≤ (S.card:ℝ) * log L + N - S.card := by
    calc
      _ ≤ ∑ a ∈ S, (log L + mass g a / mass (pair f g) a / L - 1) := by
        apply sum_le_sum
        intro a _
        have pg := mass_pos g a
        have pf := mass_pos (pair f g) a
        have h := Real.log_le_sub_one_of_pos (show 0 < mass g a / mass (pair f g) a / L by
          positivity)
        rw [Real.log_div (by positivity) lp.ne', Real.log_div pg.ne' pf.ne'] at h
        dsimp only [t]
        linarith
      _ ≤ _ := by
        rw [sum_sub_distrib,sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
          mul_one,← Finset.sum_div]
        have r : (∑ a ∈ S, mass g a / mass (pair f g) a) / L ≤ N :=
          (div_le_iff₀ lp).mpr (sumRatios f g S decode good)
        linarith
  have bad : ∑ a ∈ Sᶜ, t a ≤ (N - S.card) * log N := by
    calc
      _ ≤ ∑ _a ∈ Sᶜ, log N := by
        refine sum_le_sum fun a _ => ?_
        exact (sub_le_self _ (log_nonneg (one_mass _ _))).trans (log_le_log (mass_pos _ _) (mass_le _ _))
      _ = _ := by rw [sum_const,nsmul_eq_mul,Finset.card_compl,Nat.cast_sub (card_le_univ S)]
  change (∑ a, t a) / N ≤ log L + ((N - S.card) / N) * (1 + log N)
  rw [← Finset.sum_add_sum_compl S]
  have h : (S.card:ℝ) * log L ≤ N * log L :=
    mul_le_mul_of_nonneg_right (by unfold N; exact_mod_cast card_le_univ S)
      (Real.log_natCast_nonneg (Fintype.card J))
  field_simp
  nlinarith only [core,bad,h]

#print axioms decodeBound
#print axioms chain
#print axioms conditional_nonneg
#print axioms sumRatios
end
end Graviterra.Alphabet
