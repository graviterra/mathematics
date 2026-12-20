import TetraStereo.Combinatorics.AlphabetPlacementCoherence

/-! Plant a finite signed label along any injection of bit positions.
An injection need not extend to a permutation on all bits. On a finite
support there is such an extension, and the induced label does not depend
on the choice of support or on its complementary permutation. -/
namespace Graviterra.Seed
open SignedOrbit SignedSelection AlphabetPlacement
noncomputable section
variable {e : ℕ ↪ ℕ} {s t : Finset ℕ} {g : Perm} {l : Label}

def positions (e : ℕ ↪ ℕ) (s : Finset ℕ) : ↥s ≃ ↥(s.map e) :=
  Equiv.ofBijective (fun i => ⟨e i,Finset.mem_map.mpr ⟨i,i.property,rfl⟩⟩) (by
    constructor
    · intro i j h
      exact Subtype.ext (e.injective (congrArg Subtype.val h))
    · intro j
      obtain ⟨i,hi,hij⟩ := Finset.mem_map.mp j.property
      exact ⟨⟨i,hi⟩,Subtype.ext hij⟩)

def plant (e : ℕ ↪ ℕ) (s : Finset ℕ) : Cube s ≃ Cube (s.map e) :=
  Equiv.arrowCongr (positions e s) (Equiv.refl Bool)

@[simp] theorem plant_apply (a : Cube s) (i : ↥s) :
    plant e s a (positions e s i) = a i := by simp [plant]

theorem plant_bit (h : Sends (plant e s) g) (x : World) {i : ℕ} (hi : i ∈ s) :
    g.val x (e i) = x i := by
  have z := congrFun (h.visible x) (positions e s ⟨i,hi⟩)
  rw [plant_apply] at z
  exact z

theorem plant_exists (e : ℕ ↪ ℕ) (s : Finset ℕ) : ∃ g : Perm, Sends (plant e s) g := by
  obtain ⟨p,h⟩ := simultaneousMoves (s := fun _ : Unit => s) (t := fun _ => s.map e)
    (fun i j ne => (ne (Subsingleton.elim _ _)).elim)
    (fun i j ne => (ne (Subsingleton.elim _ _)).elim) (fun _ => plant e s)
  exact ⟨p,h ()⟩

/-- Restricting the block keeps its transferred bits. The smaller
complement consists of the old complement and the omitted bits. -/
theorem plant_restrict (h : Sends (plant e t) g) (le : s ⊆ t) :
    Sends (plant e s) g where
  visible x := by
    funext j
    obtain ⟨i,rfl⟩ := (positions e s).surjective j
    rw [plant_apply]
    exact plant_bit h x (le i.property)
  rest x y := by
    constructor
    · intro a i hi
      by_cases z : i ∈ t.map e
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp z
        rw [plant_bit h _ hj,plant_bit h _ hj]
        exact a j (fun f => hi (Finset.mem_map.mpr ⟨j,f,rfl⟩))
      · exact (h.rest x y).mp (fun j hj => a j (fun f => hj (le f))) i z
    · intro a i hi
      by_cases z : i ∈ t
      · rw [← plant_bit h x z,← plant_bit h y z]
        apply a
        intro m
        obtain ⟨j,hj,eq⟩ := Finset.mem_map.mp m
        exact hi (e.injective eq ▸ hj)
      · exact (h.rest x y).mpr
          (fun j hj => a j (fun f => hj (Finset.map_subset_map.mpr le f))) i z

def embed (e : ℕ ↪ ℕ) (l : Label) : Label :=
  rename (plant_exists e (supported_exists l).choose).choose l

theorem embed_eq (h : Supported s l) (t : Sends (plant e s) g) :
    embed e l = rename g l := by
  let u := (supported_exists l).choose
  obtain ⟨p,hp⟩ := plant_exists e (u ∪ s)
  exact ((plant_exists e u).choose_spec.unique (plant_restrict hp Finset.subset_union_left)
    (supported_exists l).choose_spec).trans
      ((plant_restrict hp Finset.subset_union_right).unique t h)

theorem embed_supported (e : ℕ ↪ ℕ) (h : Supported s l) :
    Supported (s.map e) (embed e l) := by
  obtain ⟨g,hg⟩ := plant_exists e s
  rw [embed_eq h hg]
  exact hg.supported (positions e s) h

@[simp] theorem embed_sign (e : ℕ ↪ ℕ) (l : Label) : (embed e l).sign = l.sign := rfl

@[simp] theorem embed_threshold (e : ℕ ↪ ℕ) (l : Label) :
    (embed e l).threshold = l.threshold := rfl

@[simp] theorem embed_relevel (e : ℕ ↪ ℕ) (l : Label) (p : ℚ) :
    embed e (relevel l p) = relevel (embed e l) p := by
  obtain ⟨s,h⟩ := supported_exists l
  obtain ⟨g,hg⟩ := plant_exists e s
  rw [embed_eq (supported_axis h p) hg,embed_eq h hg]
  rfl

#print axioms plant_restrict
#print axioms embed_eq
#print axioms embed_supported
#print axioms embed_relevel
end
end Graviterra.Seed
