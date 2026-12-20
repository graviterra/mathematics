import TetraStereo.Combinatorics.SeedEmbedding
import TetraStereo.Combinatorics.SeedRoute

/-! A simultaneous action across all the rows of a harmonic diagram.
The same finite permutation works for every signed label, even when
its chosen support extends beyond the support of the permutation. -/
namespace Graviterra.Seed
open SignedOrbit SignedSelection AlphabetPlacement
noncomputable section
variable {s : Finset ℕ} {m i : ℕ} {g : Perm}

private def diagonalAct (m : ℕ) (p : Equiv.Perm World) (x : World) (n : ℕ) :=
  if n.unpair.1 < m then p (x ∘ slot n.unpair.1) n.unpair.2 else x n

private theorem atSlot (m i j : ℕ) (p : Equiv.Perm World) (x : World) :
    diagonalAct m p x (slot i j) =
      if i < m then p (x ∘ slot i) j else x (slot i j) := by
  simp [diagonalAct,slot]

private theorem undoDiagonal (m : ℕ) (p : Equiv.Perm World) (x : World) :
    diagonalAct m p.symm (diagonalAct m p x) = x := by
  funext n
  obtain ⟨⟨i,j⟩,rfl⟩ := Nat.pairEquiv.surjective n
  change diagonalAct m p.symm (diagonalAct m p x) (slot i j) = x (slot i j)
  rw [atSlot]
  by_cases hi : i < m
  · have r : diagonalAct m p x ∘ slot i = p (x ∘ slot i) := by
      funext k
      rw [Function.comp_apply,atSlot,if_pos hi]
    rw [if_pos hi,r,Equiv.symm_apply_apply,Function.comp_apply]
  · rw [if_neg hi,atSlot,if_neg hi]

def inRows (m : ℕ) (s : Finset ℕ) :=
  (Finset.range m).biUnion fun i => s.map (slot i)

theorem memRows (s : Finset ℕ) (m i j : ℕ) :
    slot i j ∈ inRows m s ↔ i < m ∧ j ∈ s := by
  rw [inRows,Finset.mem_biUnion]
  constructor
  · rintro ⟨k,hk,ht⟩
    obtain ⟨a,ha,e⟩ := Finset.mem_map.mp ht
    obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.mp e
    exact ⟨Finset.mem_range.mp hk,ha⟩
  · exact fun h => ⟨i,Finset.mem_range.mpr h.1,Finset.mem_map.mpr ⟨j,h.2,rfl⟩⟩

private theorem localDiagonal (m : ℕ) {p : Equiv.Perm World} (h : LocalMap s p) :
    LocalMap (inRows m s) (diagonalAct m p) where
  outside x n hn := by
    obtain ⟨⟨i,j⟩,rfl⟩ := Nat.pairEquiv.surjective n
    change slot i j ∉ inRows m s at hn
    rw [memRows] at hn
    rw [show Nat.pairEquiv (i,j) = slot i j from rfl,atSlot]
    split
    · rename_i hi
      exact h.outside _ j (fun hj => hn ⟨hi,hj⟩)
    · rfl
  inside x y a n hn := by
    obtain ⟨⟨i,j⟩,rfl⟩ := Nat.pairEquiv.surjective n
    change slot i j ∈ inRows m s at hn
    rw [memRows] at hn
    rw [show Nat.pairEquiv (i,j) = slot i j from rfl,atSlot,atSlot,if_pos hn.1,if_pos hn.1]
    exact h.inside _ _ (fun k hk => a _ ((memRows s m i k).mpr ⟨hn.1,hk⟩)) _ hn.2

def diagonal (m : ℕ) (g : Perm) : Perm :=
  ⟨⟨diagonalAct m g.val,diagonalAct m g.val.symm,
     undoDiagonal m g.val,undoDiagonal m g.val.symm⟩,by
    obtain ⟨s,h⟩ := g.property
    exact ⟨inRows m s,localDiagonal m h.1,localDiagonal m h.2⟩⟩

theorem diagonal_within (m : ℕ) (h : Within s g.val) :
    Within (inRows m s) (diagonal m g).val :=
  ⟨localDiagonal m h.1,localDiagonal m h.2⟩

theorem diagonal_slot (g : Perm) (hi : i < m) (x : World) (j : ℕ) :
    (diagonal m g).val x (slot i j) = g.val (x ∘ slot i) j :=
  (atSlot m i j g.val x).trans (if_pos hi)

private theorem outsideSlot {p : Equiv.Perm World} (h : LocalMap s p)
    {x y : World} (a : outside (s.map (slot i)) x y) :
    outside (s.map (slot i)) (diagonalAct m p x) (diagonalAct m p y) := by
  intro n hn
  obtain ⟨⟨k,j⟩,rfl⟩ := Nat.pairEquiv.surjective n
  change slot k j ∉ s.map (slot i) at hn
  rw [show Nat.pairEquiv (k,j) = slot k j from rfl,atSlot,atSlot]
  split
  · by_cases eq : i = k
    · subst k
      have u : j ∉ s := fun z => hn (Finset.mem_map.mpr ⟨j,z,rfl⟩)
      rw [h.outside _ _ u,h.outside _ _ u]
      exact a _ hn
    · have u : x ∘ slot k = y ∘ slot k := by
        funext b
        apply a
        intro v
        obtain ⟨r,_,e⟩ := Finset.mem_map.mp v
        exact eq (Nat.pair_eq_pair.mp e).1
      rw [u]
  · exact a _ hn

theorem diagonal_rest (m i : ℕ) (h : Within s g.val) (x y : World) :
    outside (s.map (slot i)) x y ↔
      outside (s.map (slot i)) ((diagonal m g).val x) ((diagonal m g).val y) := by
  refine ⟨fun a => outsideSlot h.1 a,fun a => ?_⟩
  have b := outsideSlot (m := m) h.2 a
  change outside _ (diagonalAct m g.val.symm (diagonalAct m g.val x))
    (diagonalAct m g.val.symm (diagonalAct m g.val y)) at b
  rwa [undoDiagonal,undoDiagonal] at b

theorem diagonal_plant (hi : i < m) (h : Within s g.val) {p : Perm}
    (f : Sends (plant (slot i) s) p) :
    Sends (plant (slot i) s) (diagonal m g * p * g⁻¹) where
  visible x := by
    funext j
    obtain ⟨k,rfl⟩ := (positions (slot i) s).surjective j
    rw [plant_apply]
    change (diagonal m g).val (p.val (g.val.symm x)) (slot i k.val) = x k
    rw [diagonal_slot _ hi]
    exact (h.1.inside _ (g.val.symm x) (fun _ z => plant_bit f _ z) k.val k.property).trans
      (congrFun (g.val.apply_symm_apply x) k.val)
  rest x y := by
    change _ ↔ outside _ ((diagonal m g).val (p.val (g.val.symm x)))
      ((diagonal m g).val (p.val (g.val.symm y)))
    rw [← diagonal_rest m i h,← f.rest]
    constructor <;> intro b j hj
    · rw [h.2.outside _ _ hj,h.2.outside _ _ hj]; exact b j hj
    · simpa only [h.2.outside _ _ hj] using b j hj

theorem diagonal_embed (g : Perm) (hi : i < m) (l : Label) :
    rename (diagonal m g) (embed (slot i) l) = embed (slot i) (rename g l) := by
  obtain ⟨t,ht⟩ := g.property
  obtain ⟨u,hu⟩ := supported_exists l
  have hg : Within (t ∪ u) g.val := ht.mono Finset.subset_union_left
  have hl := supported_mono (Finset.subset_union_right (s₁ := t)) hu
  obtain ⟨p,hp⟩ := plant_exists (slot i) (t ∪ u)
  rw [embed_eq hl hp,embed_eq (rename_supported (g := g) hg hl) (diagonal_plant hi hg hp),
    ← Equiv.Perm.mul_apply,← Equiv.Perm.mul_apply,← rename_mul,← rename_mul,
    mul_assoc,inv_mul_cancel,mul_one]

theorem diagonal_exists (m : ℕ) (g : Perm) :
    ∃ h : Perm, ∀ (i : Fin m) (l : Label),
      rename h (embed (slot i.val) l) = embed (slot i.val) (rename g l) :=
  ⟨diagonal m g,fun i => diagonal_embed g i.isLt⟩

#print axioms diagonal_within
#print axioms diagonal_rest
#print axioms diagonal_embed
#print axioms diagonal_exists
end
end Graviterra.Seed
