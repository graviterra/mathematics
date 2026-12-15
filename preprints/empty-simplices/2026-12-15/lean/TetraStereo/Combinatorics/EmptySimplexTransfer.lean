import TetraStereo.Combinatorics.EmptySimplexLowerExamples

/-!
# From arbitrary homogeneous coordinates to the 25-element plane

When the subgroup has order 25, any embedded 5-plane exhausts it.
Rescaling that plane gives a bijection on each height layer, independently
of the original denominator.
-/

namespace EmptySimplex

/-- Equal layer sizes give equal point counts at every dilation. -/
theorem counts_ext {n : ℕ} (S T : Simplex (n+1))
    (h : ∀ j, Nat.card (Layer S j) = Nat.card (Layer T j)) (m : ℕ) :
    Nat.card {x // Point S m x} = Nat.card {x // Point T m x} := by
  rw [point_count, point_count]
  simp_rw [h]

assert_kernel_only counts_ext

end EmptySimplex

namespace EmptySimplexFive

open EmptySimplex Finset

/-- Every order-25 plane in the given range has a two-row presentation over
the prime field with exactly the same number of residues of every height. -/
theorem transfer_balanced (S : Simplex 15) (hc : Clear S 6) (hp : Plane S 5)
    (hcard : Nat.card ↥S.H = 25) :
    ∃ G : Matrix, Balanced G ∧ HeightSix G ∧
      ∀ j : ℕ, Nat.card (Layer S j) = coefficient G j := by
  obtain ⟨f, hf, hm⟩ := hp
  have hf' : Function.Bijective (f.codRestrict S.H hm) := by
    apply (Nat.bijective_iff_injective_and_card _).mpr
    refine ⟨fun _ _ h => hf (congrArg Subtype.val h), ?_⟩
    rw [hcard, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card]
  have kill (z : ZMod 5 × ZMod 5) : 5 • z = 0 := by
    ext <;> simp [nsmul_eq_mul, show (5 : ZMod 5) = 0 by decide]
  let g := descend f kill
  let G : Matrix := fun i => (g (1,0) i, g (0,1) i)
  have dot (x y : ZMod 5) (i : Fin 15) :
      g (x,y) i = x*(G i).1 + y*(G i).2 := by
    have hz : (x,y) = x.val • ((1,0) : ZMod 5 × ZMod 5) +
        y.val • ((0,1) : ZMod 5 × ZMod 5) := by
      ext <;> simp [nsmul_eq_mul]
    rw [hz, map_add, map_nsmul, map_nsmul]
    simp [G, nsmul_eq_mul]
  refine ⟨G, ?_, ?_, ?_⟩
  · intro x y
    simp_rw [← dot]
    exact descend_degree f kill hm (x,y)
  · intro x y hn
    have hz : (x,y) ≠ (0 : ZMod 5 × ZMod 5) := by
      intro he
      exact hn.elim (fun hx => hx (congrArg Prod.fst he)) (fun hy => hy (congrArg Prod.snd he))
    simp only [weight, ← dot]
    exact descend_high hc f kill hf hm hz
  · intro j
    have layer (z : ZMod 5 × ZMod 5) :
        weight G z.1 z.2 = 5*j ↔ (∑ i, (f z i).val) = j*S.D := by
      have eq : S.D * weight G z.1 z.2 = 5 * (∑ i, (f z i).val) := by
        simp only [weight, ← dot]
        exact descend_sum f kill z
      constructor
      · intro hh
        apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5)
        rw [← eq, hh]
        ring
      · intro hh
        apply Nat.eq_of_mul_eq_mul_left S.pos
        rw [eq, hh]
        ring
    let mapLayer : ↥(univ.filter (fun z : ZMod 5 × ZMod 5 => weight G z.1 z.2 = 5*j)) →
        Layer S j := fun z => ⟨f z.val, hm z.val, (layer z.val).mp (mem_filter.mp z.property).2⟩
    have hbij : Function.Bijective mapLayer := by
      constructor
      · intro u v he
        exact Subtype.ext (hf (congrArg Subtype.val he))
      · rintro ⟨c,hm',hj⟩
        obtain ⟨z,hz⟩ := hf'.2 ⟨c,hm'⟩
        have eq : f z = c := congrArg Subtype.val hz
        exact ⟨⟨z, mem_filter.mpr ⟨mem_univ _, (layer z).mpr (by rw [eq]; exact hj)⟩⟩,
          Subtype.ext eq⟩
    rw [← Nat.card_congr (Equiv.ofBijective mapLayer hbij), Nat.card_eq_fintype_card,
      Fintype.card_coe]
    rfl

theorem transfer (S : Simplex 15) (hc : Clear S 6) (hp : Plane S 5)
    (hcard : Nat.card ↥S.H = 25) :
    ∃ G : Matrix, HeightSix G ∧ ∀ j : ℕ, Nat.card (Layer S j) = coefficient G j := by
  obtain ⟨G, _, hh, hj⟩ := transfer_balanced S hc hp hcard
  exact ⟨G, hh, hj⟩

assert_kernel_only transfer_balanced
assert_kernel_only transfer

end EmptySimplexFive
