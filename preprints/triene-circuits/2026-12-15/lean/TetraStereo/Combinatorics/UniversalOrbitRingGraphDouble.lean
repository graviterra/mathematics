import TetraStereo.Combinatorics.UniversalOrbitRingGraphSites

/-! # The probes enumerate all double bonds without repetition

For a double bond both addresses have the same block index. Ordering by
the second address component selects one orientation. Thus counting these
ordered representatives counts geometric bonds once, including at the ends.
-/
namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.Chain
noncomputable section
variable {n : ℕ}

def Covers (a b : Address n) (u : Fin n × Fin 3) :=
  let s := probe u.1 u.2
  (a = s.a ∧ b = s.b) ∨ (a = s.b ∧ b = s.a)

private theorem shape (k : Fin n) (i : Fin 3) :
    (probe k i).a.2.val = 8*i.val ∧ (probe k i).b.2.val = 8*i.val+1 := by
  fin_cases i <;> exact ⟨rfl,rfl⟩

private theorem code {a b : Address n} {u : Fin n × Fin 3} (h : Covers a b u) :
    a.1 = u.1 ∧ a.2.val + b.2.val = 16*u.2.val+1 := by
  have k := shape u.1 u.2
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨rfl,by omega⟩

theorem unique_probe {a b : Address n} {u v : Fin n × Fin 3}
    (h : Covers a b u) (k : Covers a b v) : u = v := by
  obtain ⟨hu,eq⟩ := code h
  obtain ⟨hv,eq'⟩ := code k
  exact Prod.ext (hu.symm.trans hv) (Fin.ext (by omega))

private theorem local_double : ∀ i j : Fin 66, Triple.order i j = 2 →
    ∃ t : Fin 3, (i.val = 8*t.val ∧ j.val = 8*t.val+1) ∨
      (i.val = 8*t.val+1 ∧ j.val = 8*t.val) := by
  decide +kernel

theorem double_iff {a b : Address n} :
    bond a b = 2 ↔ ∃! u : Fin n × Fin 3, Covers a b u := by
  constructor
  · intro h
    obtain ⟨ha,hb,_⟩ := endpoints (a := a) (b := b) (by omega)
    have k : a.1 = b.1 := by
      by_contra e
      rw [off_block e ha hb] at h
      unfold forward at h
      split_ifs at h <;> omega
    rcases a with ⟨k₁,i⟩
    rcases b with ⟨k₂,j⟩
    change k₁ = k₂ at k
    subst k₂
    rw [same_bond ha hb] at h
    obtain ⟨t,p⟩ := local_double i j h
    have q := shape k₁ t
    have hit : Covers (k₁,i) (k₁,j) (k₁,t) := by
      rcases p with e|e
      · exact Or.inl ⟨Prod.ext rfl (Fin.ext (e.1.trans q.1.symm)),
          Prod.ext rfl (Fin.ext (e.2.trans q.2.symm))⟩
      exact Or.inr ⟨Prod.ext rfl (Fin.ext (e.1.trans q.2.symm)),
          Prod.ext rfl (Fin.ext (e.2.trans q.1.symm))⟩
    exact ⟨_,hit,fun _ hu => unique_probe hu hit⟩
  rintro ⟨u,hu,_⟩
  rcases hu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (probe_topology u.1 u.2).1
  rw [comm]
  exact (probe_topology u.1 u.2).1

abbrev Double (n : ℕ) :=
  {p : Address n × Address n // bond p.1 p.2 = 2 ∧ p.1.2.val < p.2.2.val}

def representative (u : Fin n × Fin 3) : Double n :=
  ⟨((probe u.1 u.2).a,(probe u.1 u.2).b),(probe_topology u.1 u.2).1,
    by dsimp only; rw [(shape _ _).1,(shape _ _).2]; omega⟩

theorem representative_bijective (n : ℕ) :
    Function.Bijective (representative (n := n)) := by
  constructor
  · intro u v h
    have e (w : Fin n × Fin 3) :
        Covers (representative w).val.1 (representative w).val.2 w := Or.inl ⟨rfl,rfl⟩
    exact unique_probe (e u) (by rw [h]; exact e v)
  rintro ⟨⟨a,b⟩,h,lt⟩
  obtain ⟨u,p,_⟩ := double_iff.mp h
  change Covers a b u at p
  change a.2.val < b.2.val at lt
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨u,rfl⟩
  have k := shape u.1 u.2
  omega

theorem double_count (n : ℕ) : Fintype.card (Double n) = 3*n := by
  rw [← Fintype.card_congr (Equiv.ofBijective _ (representative_bijective n))]
  simp [Nat.mul_comm]

assert_kernel_only unique_probe
assert_kernel_only double_iff
assert_kernel_only representative_bijective
assert_kernel_only double_count
end
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.Chain
