import TetraStereo.Combinatorics.AlphabetObservation
import Mathlib.Analysis.SpecificLimits.Basic

/-! Normalized entropy profiles of separately coded alphabets. All
limits concern ordinary sequences, including unequal-sized cells. -/
namespace Graviterra.Alphabet
open Fintype Real Filter Topology
open scoped Classical
noncomputable section
variable {A B X Y ι : Type} [Fintype A] [Fintype B]

theorem entropy_post (f : A → X) (e : X ≃ Y) :
    entropy (fun a => e (f a)) = entropy f := by
  have h (a : A) : mass (fun t => e (f t)) a = mass f a := by
    simp only [mass,Equiv.apply_eq_iff_eq]
  simp only [entropy,h]

theorem entropy_product [Nonempty A] [Nonempty B] (f : A → X) (g : B → Y) :
    entropy (fun a : A × B => (f a.1,g a.2)) = entropy f + entropy g := by
  have m (a : A × B) : mass (fun t : A × B => (f t.1,g t.2)) a =
      mass f a.1 * mass g a.2 := by
    have q : (Finset.univ.filter fun t : A × B => (f t.1,g t.2) = (f a.1,g a.2)) =
        (Finset.univ.filter fun b => f b = f a.1) ×ˢ
        (Finset.univ.filter fun b => g b = g a.2) := by
      ext b
      simp
    have eq := congrArg (fun s : Finset (A × B) => (s.card:ℝ)) q
    dsimp only at eq
    rw [Finset.card_product,Nat.cast_mul] at eq
    unfold mass
    convert eq using 2
    apply congrArg Finset.card
    ext b
    simp
  have ka : 0 < (card A:ℝ) := by exact_mod_cast Fintype.card_pos (α := A)
  have kb : 0 < (card B:ℝ) := by exact_mod_cast Fintype.card_pos (α := B)
  rw [entropy,entropy,entropy,card_prod,Nat.cast_mul,Real.log_mul ka.ne' kb.ne']
  simp_rw [m,Real.log_mul (mass_pos _ _).ne' (mass_pos _ _).ne']
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Finset.mul_sum]
  field_simp
  ring

theorem entropy_power [Nonempty A] (f : A → X) (n : ℕ) :
    entropy (fun a : Fin n → A => f ∘ a) = n * entropy f := by
  induction n with
  | zero =>
    have h (a : Fin 0 → A) : mass (fun t : Fin 0 → A => f ∘ t) a = 1 := by
      have eq (b : Fin 0 → A) : f ∘ b = f ∘ a := by rw [Subsingleton.elim b a]
      simp [mass,eq]
    simp [entropy,h]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => A)
    let d := Fin.consEquiv (fun _ : Fin (n+1) => X)
    have h (a : A × (Fin n → A)) : f ∘ (e a) = d (f a.1,f ∘ a.2) :=
      Fin.comp_cons f _ _
    rw [← entropy_perm e]
    simp_rw [h]
    rw [entropy_post _ d,entropy_product f (fun a : Fin n → A => f ∘ a),ih,Nat.cast_add,
      Nat.cast_one]
    ring

variable [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
abbrev Outcomes (D : ι → ℕ) := ∀ i, Fin (D i)

def observeWord (f : Outcomes D → X) (n : ℕ) (a : Words D n) (j : Fin n) :=
  f (fun i => a i j)

def observeCode (pos : ∀ i, 0 < D i) (f : Outcomes D → X) (n : ℕ)
    (a : Inputs D n) := observeWord f n ((block pos n).read a)

theorem idealEntropy (pos : ∀ i, 0 < D i) (f : Outcomes D → X) (n : ℕ) :
    entropy (observeWord f n) = n * entropy f := by
  haveI : Nonempty (Outcomes D) := ⟨fun i => ⟨0,pos i⟩⟩
  let e := Equiv.piComm (fun i (_ : Fin n) => Fin (D i))
  exact (entropy_perm e (fun a : Fin n → Outcomes D => f ∘ a)).trans (entropy_power f n)

theorem profileError (pos : ∀ i, 0 < D i) (f : Outcomes D → X) {n : ℕ} (hn : 1 ≤ n) :
    dist (entropy (observeCode pos f n) / n) (entropy f) ≤
      2 * card ι * (1 + (∑ i, (logb 2 (D i) + 3)) * log 2) / √(n:ℝ) := by
  have h := blockObservation pos hn (observeWord f n)
  rw [idealEntropy pos f] at h
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  have q : 0 < √(n:ℝ) := by positivity
  rw [Real.dist_eq,div_sub' p.ne',abs_div,abs_of_pos p]
  refine (div_le_div_of_nonneg_right h p.le).trans_eq ?_
  rw [div_eq_div_iff p.ne' q.ne',mul_assoc,← sq,Real.sq_sqrt p.le]

/-- Ordinary convergence for each level of the original finite chain. -/
theorem profileLimit (pos : ∀ i, 0 < D i) (f : Outcomes D → X) :
    Tendsto (fun n : ℕ => entropy (observeCode pos f n) / n) atTop (𝓝 (entropy f)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Tendsto.div_atTop (tendsto_const_nhds (x :=
      2 * card ι * (1 + (∑ i, (logb 2 (D i) + 3)) * log 2)))
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    (Eventually.of_forall (fun _ => dist_nonneg)) ?_
  exact (eventually_ge_atTop 1).mono fun _ h => profileError pos f h

#print axioms entropy_product
#print axioms entropy_power
#print axioms idealEntropy
#print axioms profileError
#print axioms profileLimit
end
end Graviterra.Alphabet
