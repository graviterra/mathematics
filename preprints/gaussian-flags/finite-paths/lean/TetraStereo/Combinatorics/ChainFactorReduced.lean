import TetraStereo.Combinatorics.ChainFactorModel

/-! # Uniqueness against every reduced full-product representation

The loss set and number of digits are consequences of the encoding.
The reduced hypotheses are strict ordering of times and no singleton
digits. The same loss-set conclusion permits ties as well.
-/
namespace Graviterra.ChainFactor
noncomputable section
variable {α : Type} {m n : ℕ} {P : ℝ → Setoid α} {d : Fin m → ℕ}
    {e : α ≃ (∀ i, Fin (d i))} {t : Fin m → ℝ}

theorem Reads.actual (u : Reads P t e) (s : Antitone t) (r : ∀ i, 1 < d i) :
    Set.range t = lossSet P := by
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    let x : ∀ j, Fin (d j) := fun j => ⟨0,Nat.zero_lt_of_lt (r j)⟩
    let y := Function.update x i (⟨1,r i⟩ : Fin (d i))
    have diff : e (e.symm y) i ≠ e (e.symm x) i := by
      rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
      unfold y
      rw [Function.update_self]
      exact fun h => (show (1:ℕ) ≠ 0 from one_ne_zero) (congrArg Fin.val h)
    have prior : Same i.castSucc (e (e.symm y)) (e (e.symm x)) := by
      rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
      exact before i x _
    exact ⟨e.symm y,e.symm x,fun h => diff (congrArg (fun a => e a i) h),
      u.first_time s i prior diff⟩
  rintro ⟨x,y,ne,rfl⟩
  obtain ⟨i,a,b⟩ := first_diff ne e
  exact ⟨i,(u.first_time s i a b).symm⟩

theorem length_unique {b : Fin n → ℕ} {v : Fin n → ℝ} {f : α ≃ (∀ i, Fin (b i))}
    (u : Reads P t e) (s : StrictAnti t) (r : ∀ i, 1 < d i)
    (w : Reads P v f) (a : StrictAnti v) (c : ∀ i, 1 < b i) : m = n :=
  (count s (u.actual s.antitone r)).trans (count a (w.actual a.antitone c)).symm

theorem parameters_unique {b : Fin m → ℕ} {v : Fin m → ℝ} {f : α ≃ (∀ i, Fin (b i))}
    (u : Reads P t e) (s : StrictAnti t) (r : ∀ i, 1 < d i)
    (w : Reads P v f) (a : StrictAnti v) (c : ∀ i, 1 < b i) :
    t = v ∧ d = b ∧ Triangular (e.symm.trans f) := by
  have ht := times_unique s (u.actual s.antitone r) a (w.actual a.antitone c)
  subst v
  haveI : Nonempty α := ⟨e.symm (fun j => ⟨0,Nat.zero_lt_of_lt (r j)⟩)⟩
  exact ⟨rfl,widths_unique s u w,u.change s w⟩

#print axioms Reads.actual
#print axioms length_unique
#print axioms parameters_unique
end
end Graviterra.ChainFactor
