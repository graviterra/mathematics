import TetraStereo.Combinatorics.AlphabetVariation

/-! Couple every observation of the coded word to its ideal law.
A spare uniform word allows an exact matching on enlarged carriers.
Consequently the entropy estimate holds for every partition, including
partitions with unequal cell sizes. -/
namespace Graviterra.Alphabet
open Fintype Real
open scoped Classical
noncomputable section
variable {A B X W ι : Type} [Fintype A] [Fintype B] [Fintype W]

theorem entropy_perm (e : A ≃ B) (f : B → X) :
    entropy (fun a => f (e a)) = entropy f := by
  have m (a : A) : mass (fun t => f (e t)) a = mass f (e a) := by
    have q : (Finset.univ.filter fun t => f (e t) = f (e a)).map e.toEmbedding =
        Finset.univ.filter (fun b => f b = f (e a)) := by
      ext b
      simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,Equiv.toEmbedding_apply]
      exact ⟨fun ⟨t,h,g⟩ => g ▸ h,fun h => ⟨e.symm b,by simpa using h,e.apply_symm_apply b⟩⟩
    unfold mass
    rw [← q,Finset.card_map]
  rw [entropy,entropy,card_congr e]
  simp_rw [m]
  rw [e.sum_comp (fun b => log (mass f b))]

theorem entropy_fst [Nonempty A] (f : A → X) (k : ℕ) (hk : 0 < k) :
    entropy (fun a : A × Fin k => f a.1) = entropy f := by
  have m (a : A × Fin k) : mass (fun t : A × Fin k => f t.1) a = mass f a.1 * k := by
    have q : (Finset.univ.filter fun t : A × Fin k => f t.1 = f a.1) =
        (Finset.univ.filter fun b => f b = f a.1) ×ˢ Finset.univ := by
      ext b
      simp
    unfold mass
    rw [q,Finset.card_product,Finset.card_univ,card_fin,Nat.cast_mul]
  have ka : 0 < (card A:ℝ) := by exact_mod_cast Fintype.card_pos (α := A)
  have kc : 0 < (k:ℝ) := by exact_mod_cast hk
  rw [entropy,entropy,card_prod,card_fin,Nat.cast_mul,Real.log_mul ka.ne' kc.ne']
  simp_rw [m,Real.log_mul (mass_pos _ _).ne' kc.ne']
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,card_fin,nsmul_eq_mul,← Finset.mul_sum,
    Finset.sum_add_distrib]
  field_simp
  ring

theorem entropy_near [Nonempty A] (f g : A → X) (S : Finset A)
    (agree : ∀ a ∈ S, f a = g a) :
    |entropy f - entropy g| ≤ delta S * (1 + log (card A)) := by
  have bound (u v : A → X) (h : ∀ a ∈ S, u a = v a) :
      entropy u - entropy v ≤ delta S * (1 + log (card A)) := by
    have k := decodeBound u v S (fun x (_ : Unit) => x) (fun a ha => ⟨(),h a ha⟩)
    have l := conditional_nonneg v u
    have eq : entropy (pair v u) = entropy (pair u v) := by
      have m (a : A) : mass (pair v u) a = mass (pair u v) a := by
        apply le_antisymm <;> exact mass_le_of_refines _ _
          (fun _ _ e => congrArg Prod.swap e) _
      simp only [entropy,m]
    rw [chain,eq] at l
    rw [chain,card_unit,Nat.cast_one,log_one] at k
    linarith
  rw [abs_sub_le_iff]
  exact ⟨bound f g agree,bound g f (fun a ha => (agree a ha).symm)⟩

/-- Entropy discrepancy for all observations of one rectangle. -/
theorem observation [Nonempty A] [Nonempty W] (r : Rectangle A W) (f : W → X) :
    |entropy (fun a => f (r.read a)) - entropy f| ≤
      (r.loss:ℝ) / card A * (1 + log (card A) + log (card W)) := by
  let s : Rectangle (W × Fin (card A)) W :=
    ⟨card A,Function.Embedding.refl _,Prod.fst,fun _ => rfl⟩
  have ka := Fintype.card_pos (α := A)
  have kw := Fintype.card_pos (α := W)
  haveI : Nonempty (Fin (card W)) := ⟨⟨0,kw⟩⟩
  have ss : s.loss = 0 := by simp [s,Rectangle.loss]
  obtain ⟨e,G,h,m⟩ := ((r.pad (card W))).matchWords s
    (by simp [mul_comm]) (Equiv.refl W)
  rw [ss,max_eq_left (Nat.zero_le _),Rectangle.loss_pad,card_prod,card_fin] at h
  have d : delta G = (r.loss:ℝ) / card A := by
    have z : (G.card:ℝ) + r.loss * (card W:ℝ) = (card A:ℝ) * card W := by exact_mod_cast h
    rw [delta,card_prod,card_fin,Nat.cast_mul,sub_eq_of_eq_add' z.symm]
    have p : (card W:ℝ) ≠ 0 := by positivity
    rw [mul_div_mul_right _ _ p]
  have k := entropy_near (fun a : A × Fin (card W) => f (r.read a.1))
    (fun a => f (e a).1) G (fun a ha => congrArg f (m a ha).symm)
  rw [entropy_perm e (fun a => f a.1),entropy_fst f _ ka,
    entropy_fst (fun a => f (r.read a)) _ kw,d,card_prod,card_fin,Nat.cast_mul,
    log_mul (by positivity) (by positivity),← add_assoc] at k
  exact k

/-- Uniform sqrt n bound on the discrepancy of every visible partition,
with no assumption about the sizes or number of its cells. -/
theorem blockObservation [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
    (pos : ∀ i, 0 < D i) {n : ℕ} (hn : 1 ≤ n) (f : Words D n → X) :
    |entropy (fun a => f ((block pos n).read a)) - entropy f| ≤
      2 * card ι * (1 + (∑ i, (logb 2 (D i) + 3)) * log 2) * √(n:ℝ) := by
  haveI : Nonempty (Words D n) := ⟨fun i _ => ⟨0,pos i⟩⟩
  haveI : Nonempty (Inputs D n) := ⟨fun _ => ⟨0,by positivity⟩⟩
  let r := block pos n
  have cw : card (Words D n) ≤ card (Inputs D n) := by
    refine (Nat.le_mul_of_pos_right _ (blockPos pos n)).trans ?_
    have h := (block pos n).balance
    omega
  have el : log (card (Words D n)) ≤ log (card (Inputs D n)) :=
    log_le_log (by exact_mod_cast Fintype.card_pos (α := Words D n)) (by exact_mod_cast cw)
  have d : delta r.good = (r.loss:ℝ) / card (Inputs D n) := by
    have h := r.balance
    rw [delta,Rectangle.card_good,Nat.cast_mul]
    have b : (card (Words D n):ℝ) * r.copies + r.loss = card (Inputs D n) := by
      exact_mod_cast h
    rw [sub_eq_of_eq_add' b.symm]
  have k := exceptionCost r.good (p := card ι) (n := n) (by
    rw [Rectangle.card_good]
    exact blockLoss pos n) (blockSize pos hn)
  rw [d] at k
  refine (observation r f).trans ?_
  have z : 0 ≤ (r.loss:ℝ) / card (Inputs D n) := by positivity
  have x := mul_le_mul_of_nonneg_left el z
  nlinarith only [z,x,k]

#print axioms blockObservation
#print axioms entropy_fst
#print axioms entropy_near
#print axioms observation
end
end Graviterra.Alphabet
