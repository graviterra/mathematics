import TetraStereo.Combinatorics.SeedRoute
import TetraStereo.Combinatorics.SeedEmbedding

/-! # Copying prescribed bit blocks at arbitrary positive multiplicities

The input blocks stay in their given positions. Every row of the output
may have its own bit embedding. Pairwise disjointness of the images suffices,
even if some images use the original bits. The default placement puts the
outputs beyond the whole input, with a common bit injection for each copy
number. Empty bit blocks are allowed.
-/
namespace Graviterra.CopyLayout
open SignedOrbit SignedSelection AlphabetPlacement
noncomputable section

variable {d : ℕ} (hd : 0 < d) (s : Fin d → Finset ℕ)
    (hs : Pairwise fun i j => Disjoint (s i) (s j))
    (q : Fin d → ℕ) (hq : ∀ i, 0 < q i)

private def owner (l : Label) : Fin d :=
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  Classical.epsilon fun i => Supported (s i) l

section
variable (u : Index q → ℕ ↪ ℕ)
    (hu : Pairwise fun a b => Disjoint ((s a.1).map (u a)) ((s b.1).map (u b)))

/-- Actual signed placement for prescribed embeddings, allowing overlaps
between the source and target families. -/
def place : Placement where
  count := d
  source := s
  separate := hs
  copies := q
  positive := hq
  target j := (s j.1).map (u j)
  fresh := hu
  send j := (Seed.plant_exists (u j) (s j.1)).choose
  input j := (Seed.plant_exists (u j) (s j.1)).choose_spec.input
  rest j := (Seed.plant_exists (u j) (s j.1)).choose_spec.rest
  block l := owner hd s (relevel l 0)
  common _ _ a b := congrArg (owner hd s) (Label.ext a rfl b)

theorem place_routes (i : Fin d) (l : Label) (hl : Supported (s i) l) :
    (place hd s hs q hq u hu).block l = i := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have a := supported_axis hl 0
  have b : Supported (s (owner hd s (relevel l 0))) (relevel l 0) :=
    Classical.epsilon_spec (p := fun j => Supported (s j) (relevel l 0)) ⟨i,a⟩
  exact by_contra fun ne => exclusive b a (hs ne)

/-- The prescribed embedding is realized at every bit. -/
theorem place_bit (j : Index q) (x : World) {i : ℕ} (hi : i ∈ s j.1) :
    ((place hd s hs q hq u hu).send j).val x (u j i) = x i :=
  Seed.plant_bit (Seed.plant_exists (u j) (s j.1)).choose_spec x hi

theorem place_label (j : Index q) {l : Label} (hl : Supported (s j.1) l) :
    rename ((place hd s hs q hq u hu).send j) l = Seed.embed (u j) l :=
  (Seed.embed_eq hl (Seed.plant_exists (u j) (s j.1)).choose_spec).symm
end

/-- A common row for each copy number, above all source positions. -/
def row (k : ℕ) : ℕ ↪ ℕ := Seed.slot ((Finset.univ.biUnion s).sup id + 1 + k)

theorem row_free (i j : Fin d) (k : ℕ) : Disjoint (s i) ((s j).map (row s k)) := by
  apply Finset.disjoint_left.mpr
  intro n hn h
  obtain ⟨m,_,rfl⟩ := Finset.mem_map.mp h
  have le : row s k m ≤ (Finset.univ.biUnion s).sup id :=
    Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hn⟩)
  have lt : (Finset.univ.biUnion s).sup id + 1 + k ≤ row s k m :=
    Nat.left_le_pair _ _
  omega

include hs in
theorem row_fresh : Pairwise fun a b : Index q =>
    Disjoint ((s a.1).map (row s a.2.val)) ((s b.1).map (row s b.2.val)) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ ne
  by_cases e : k.val = l.val
  · change Disjoint ((s i).map (row s k.val)) ((s j).map (row s l.val))
    rw [e]
    apply (Finset.disjoint_map _).mpr
    apply hs
    intro eq
    subst j
    exact ne (congrArg (Sigma.mk i) (Fin.ext e))
  exact Seed.slotsApart (by simpa using e) _ _

def build : Placement :=
  place hd s hs q hq (fun a => row s a.2.val) (row_fresh s hs q)

theorem routes (i : Fin d) (l : Label) (hl : Supported (s i) l) :
    (build hd s hs q hq).block l = i := place_routes _ _ _ _ _ _ _ i l hl

theorem free (i : Fin d) (j : Index q) :
    Disjoint (s i) ((build hd s hs q hq).target j) := row_free _ _ _ _

theorem bit (j : Index q) (x : World) {i : ℕ} (hi : i ∈ s j.1) :
    ((build hd s hs q hq).send j).val x (row s j.2.val i) = x i :=
  place_bit _ _ _ _ _ _ _ j x hi

theorem label (j : Index q) {l : Label} (hl : Supported (s j.1) l) :
    rename ((build hd s hs q hq).send j) l = Seed.embed (row s j.2.val) l :=
  place_label _ _ _ _ _ _ _ j hl

/-- One block with a definitionally constant routing function. -/
abbrev single (b : Finset ℕ) (n : ℕ) (hn : 0 < n) : Placement :=
  { build (d := 1) (by decide) (fun _ => b)
      (fun i j ne => (ne (Subsingleton.elim i j)).elim) (fun _ => n) (fun _ => hn) with
    count := 1
    source := fun _ => b
    copies := fun _ => n
    block := fun _ => (0 : Fin 1)
    common := fun _ _ _ _ => rfl }

theorem single_routes (b : Finset ℕ) (n : ℕ) (hn : 0 < n) (l : Label) :
    (single b n hn).block l = 0 := rfl

theorem single_free (b : Finset ℕ) (n : ℕ) (hn : 0 < n) (j : Fin n) :
    Disjoint b ((single b n hn).target ⟨0,j⟩) :=
  row_free (fun _ : Fin 1 => b) 0 0 j.val

#print axioms place_routes
#print axioms place_bit
#print axioms place_label
#print axioms routes
#print axioms free
#print axioms bit
#print axioms label
#print axioms single
#print axioms single_routes
#print axioms single_free
end
end Graviterra.CopyLayout
