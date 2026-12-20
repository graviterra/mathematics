import TetraStereo.Combinatorics.SeedStages

/-! The first n+1 positions of the q(n+1)-slot chart give the moved
original row. Reading all positions gives the replications in their
actual order, on the very same signed labels. -/
namespace Graviterra.Seed
open SignedOrbit SignedSelection Harmonic
noncomputable section

variable (P : Placement) (l : Label) (n : ℕ)
abbrev width (P : Placement) (l : Label) := P.copies (P.block l)

def which (k : ℕ) : Fin (width P l) := ⟨k % width P l,Nat.mod_lt _ (P.positive _)⟩

def translated (j : Fin (width P l)) : Label := rename (P.send ⟨P.block l,j⟩) l

def packed (k : ℕ) : Label :=
  embed (slot (k / width P l)) (translated P l (which P l k))

def target (j : Fin (width P l)) := P.target ⟨P.block l,j⟩

def region (k : ℕ) := (target P l (which P l k)).map (slot (k / width P l))

theorem copyDis : Pairwise fun i j => Disjoint (target P l i) (target P l j) :=
  fun _ _ ne => P.fresh fun e => ne (by simpa using e)

theorem regionDis : Pairwise fun i j : ℕ => Disjoint (region P l i) (region P l j) := by
  intro i j ne
  by_cases e : i / width P l = j / width P l
  · unfold region
    rw [e]
    refine (Finset.disjoint_map _).mpr (copyDis P l ?_)
    intro h
    have u : i % width P l = j % width P l := congrArg Fin.val h
    apply ne
    conv_lhs => rw [← Nat.mod_add_div i (width P l),u,e]
    exact Nat.mod_add_div _ _
  exact slotsApart e _ _

theorem translatedOn (h : owns P l) (j : Fin (width P l)) :
    Supported (target P l j) (translated P l j) :=
  sendSupport (P.input ⟨P.block l,j⟩) (P.rest _) h

theorem packedOn (h : owns P l) (k : ℕ) :
    Supported (region P l k) (packed P l k) :=
  embed_supported _ (translatedOn P l h _)

def sumCopies : Code := ∑ j : Fin (width P l), rowCode n (translated P l j)

theorem packedWeights :
    (∑ k : Fin (width P l * (n+1)), HarmonicCopy.copy (n+1) (width P l) k.val •
      point (packed P l k.val)) = (Real.sqrt (width P l))⁻¹ • sumCopies P l n := by
  let e : (Fin (width P l) × Fin (n+1)) ≃ Fin (width P l * (n+1)) :=
    finProdFinEquiv.trans (HarmonicCopy.slot (n+1) (width P l))
  rw [← e.sum_comp (fun k => HarmonicCopy.copy (n+1) (width P l) k.val •
    point (packed P l k.val)),Fintype.sum_prod_type,sumCopies,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [rowCode,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hq : 0 < width P l := P.positive _
  have place : packed P l (e (j,k)).val = embed (slot k.val) (translated P l j) := by
    have pos : (e (j,k)).val = j.val + width P l * k.val := by
      simp only [e,Equiv.trans_apply,HarmonicCopy.slot,Equiv.symm_apply_apply,
        Equiv.prodComm_apply]
      rfl
    unfold packed
    rw [pos,Nat.add_mul_div_left _ _ hq,Nat.div_eq_of_lt j.isLt,zero_add,
      show which P l (j.val + width P l * k.val) = j from Fin.ext
        (by simp [which,Nat.mod_eq_of_lt j.isLt])]
  rw [place,smul_smul]
  simp only [e,Equiv.trans_apply,HarmonicCopy.copy_arranged,weight,div_eq_mul_inv,
    mul_comm (Real.sqrt (width P l))⁻¹]

def Wired (g : Perm) :=
  ∀ a : Ix P (n+1), ∀ l : Label, Supported (P.source a.1) l →
    rename g (embed (slot a.2.val) l) =
      embed (slot (lane P a)) (rename (P.send (col P a)) l)

theorem firstWeights {g : Perm} (hg : Wired P n g) (hl : owns P l) :
    (∑ k : Fin (width P l * (n+1)), HarmonicCopy.padded (n+1) k.val •
      point (packed P l k.val)) = actCode g (rowCode n l) := by
  let f := fun k : ℕ => HarmonicCopy.padded (n+1) k • point (packed P l k)
  rw [Fin.sum_univ_eq_sum_range f (width P l * (n+1))]
  have hq : 0 < width P l := P.positive _
  have z : ∑ i ∈ Finset.range (n+1), f i = ∑ i ∈ Finset.range (width P l * (n+1)), f i := by
    refine Finset.sum_subset (Finset.range_mono (Nat.le_mul_of_pos_left _ hq)) ?_
    intro i _ hi
    rw [Finset.mem_range] at hi
    simp only [f,HarmonicCopy.padded,if_neg hi,zero_smul]
  rw [← z,← Fin.sum_univ_eq_sum_range f,rowCode,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  have eq : rename g (embed (slot k.val) l) = packed P l k.val :=
    hg (P.block l,k) l hl
  rw [map_smul,movePoint,eq]
  unfold f
  rw [HarmonicCopy.padded_head k.isLt]
  rfl

#print axioms regionDis
#print axioms packedWeights
#print axioms firstWeights
end
end Graviterra.Seed
