import TetraStereo.Combinatorics.SignedSelection

/-!
# Finite block bijections acting on actual signed labels

Moving a block has two requirements. Its output must realize the given
permutation on the visible cube and equality of the complementary strings
must be preserved. The second requirement is needed for negative labels.
-/
namespace Graviterra.AlphabetPlacement
open SignedOrbit SignedSelection
noncomputable section
variable {s t : Finset ℕ}

/-- A realization of a prescribed finite bijection on the world of bits. -/
structure Sends (e : Cube s ≃ Cube t) (g : Perm) : Prop where
  visible : ∀ x, restrict t (g.val x) = e (restrict s x)
  rest : ∀ x y, outside s x y ↔ outside t (g.val x) (g.val y)

theorem Sends.input {e : Cube s ≃ Cube t} {g : Perm} (h : Sends e g) (x y : World) :
    agrees s x y ↔ agrees t (g.val x) (g.val y) := by
  have same (s : Finset ℕ) (a b : World) : agrees s a b ↔ restrict s a = restrict s b :=
    ⟨fun h => funext fun i => h i i.property,fun h i hi => congrFun h ⟨i,hi⟩⟩
  rw [same,same,h.visible,h.visible,e.injective.eq_iff]

private def swap (e : Cube s ≃ Cube t) (x : World) :=
  splice t (e (restrict s x)) (splice s (e.symm (restrict t x)) x)

private theorem forward (e : Cube s ≃ Cube t) (x : World) :
    restrict t (swap e x) = e (restrict s x) := restrict_splice _ _

private theorem backward (d : Disjoint s t) (e : Cube s ≃ Cube t) (x : World) :
    restrict s (swap e x) = e.symm (restrict t x) := by
  funext i
  have hi : i.val ∉ t := Finset.disjoint_left.mp d i.property
  simp [swap,splice,restrict,hi,i.property]

private theorem swapLocal (e : Cube s ≃ Cube t) : LocalMap (s ∪ t) (swap e) := by
  constructor
  · intro x i hi
    simp only [Finset.mem_union,not_or] at hi
    simp [swap,splice,hi.1,hi.2]
  · intro x y h i hi
    have a : restrict s x = restrict s y :=
      funext fun j => h j (Finset.mem_union_left _ j.property)
    have b : restrict t x = restrict t y :=
      funext fun j => h j (Finset.mem_union_right _ j.property)
    simp only [swap,a,b,splice,h i hi]

private theorem swapTwice (d : Disjoint s t) (e : Cube s ≃ Cube t) (x : World) :
    swap e (swap e x) = x := by
  funext i
  by_cases hi : i ∈ s
  · have h := backward d e (swap e x)
    rw [forward,Equiv.symm_apply_apply] at h
    exact congrFun h ⟨i,hi⟩
  by_cases hj : i ∈ t
  · have h := forward e (swap e x)
    rw [backward d,Equiv.apply_symm_apply] at h
    exact congrFun h ⟨i,hj⟩
  simp [swap,splice,hi,hj]

private theorem complement (d : Disjoint s t) (e : Cube s ≃ Cube t) (x y : World) :
    outside s x y ↔ outside t (swap e x) (swap e y) := by
  constructor
  · intro h i hi
    have a : restrict t x = restrict t y :=
      funext fun j => h j (Finset.disjoint_left.mp d.symm j.property)
    by_cases h' : i ∈ s
    · simp [swap,splice,hi,h',a]
    · simp [swap,splice,hi,h',h i h']
  · intro h i hi
    have a : restrict s (swap e x) = restrict s (swap e y) :=
      funext fun j => h j (Finset.disjoint_left.mp d j.property)
    rw [backward d,backward d,e.symm.injective.eq_iff] at a
    by_cases h' : i ∈ t
    · exact congrFun a ⟨i,h'⟩
    · simpa [swap,splice,hi,h'] using h i h'

def exchange (d : Disjoint s t) (e : Cube s ≃ Cube t) : Perm :=
  ⟨⟨swap e,swap e,swapTwice d e,swapTwice d e⟩,s ∪ t,swapLocal e,swapLocal e⟩

theorem sends_exchange (d : Disjoint s t) (e : Cube s ≃ Cube t) :
    Sends e (exchange d e) := ⟨forward e,complement d e⟩

theorem exchange_within (d : Disjoint s t) (e : Cube s ≃ Cube t) :
    Within (s ∪ t) (exchange d e).val := ⟨swapLocal e,swapLocal e⟩

private theorem undo_restrict (k : Equiv.Perm (Cube s)) (x : World) :
    restrict s ((lift s k).val.symm x) = k.symm (restrict s x) := restrict_splice _ _

private theorem undo_outside (k : Equiv.Perm (Cube s)) (x y : World) :
    outside s ((lift s k).val.symm x) ((lift s k).val.symm y) ↔ outside s x y := by
  have ext := (lift_within k).2.outside
  exact ⟨fun h i hi => by simpa only [ext x i hi,ext y i hi] using h i hi,
    fun h i hi => by rw [ext x i hi,ext y i hi]; exact h i hi⟩

private theorem primitive_iff (u : ↥s ≃ ↥t) (i : ↥s)
    {a b c d : World} (rest : outside s a b ↔ outside t c d)
    (ha : ∀ j : ↥s, c (u j) = a j) (hb : ∀ j : ↥s, d (u j) = b j)
    (sign : Bool) : (primitive i sign).r a b ↔ (primitive (u i) sign).r c d := by
  cases sign
  · change (∀ j, j ≠ i.val → a j = b j) ↔ ∀ j, j ≠ (u i).val → c j = d j
    constructor
    · intro h j hj
      by_cases z : j ∈ t
      · obtain ⟨k,hk⟩ := u.surjective ⟨j,z⟩
        have e : k.val ≠ i.val := fun eq =>
          hj (congrArg Subtype.val (hk.symm.trans (congrArg u (Subtype.ext eq))))
        exact (show c (⟨j,z⟩ : ↥t) = d (⟨j,z⟩ : ↥t) from by rw [← hk,ha,hb]; exact h k e)
      · exact rest.mp (fun k h' => h k (fun f => h' (f.symm ▸ i.property))) j z
    · intro h j hj
      by_cases z : j ∈ s
      · let k : ↥s := ⟨j,z⟩
        have e : (u k).val ≠ (u i).val := fun eq =>
          hj (congrArg Subtype.val (u.injective (Subtype.ext eq)))
        exact (ha k).symm.trans ((h _ e).trans (hb k))
      · exact rest.mpr (fun k h' => h k (fun f => h' (f.symm ▸ (u i).property))) j z
  · change a i = b i ↔ c (u i) = d (u i)
    rw [ha,hb]

/-- Every supported label is moved to a supported label. The result
allows a nonlinear bijection of the block and retains the sign. -/
theorem Sends.supported {e : Cube s ≃ Cube t} {g : Perm} (h : Sends e g)
    (u : ↥s ≃ ↥t) {l : Label} (hl : Supported s l) : Supported t (rename g l) := by
  obtain ⟨i,hi,k,hk,hl⟩ := hl
  obtain ⟨a,rfl⟩ := exists_lift (g := k) hk
  let w : Cube s ≃ Cube t := Equiv.arrowCongr u (Equiv.refl Bool)
  let b := (w.symm.trans a).trans e
  let v : ↥s := ⟨i,hi⟩
  refine ⟨u v,(u v).property,lift t b,lift_within b,?_⟩
  rw [rename_sign,rename_threshold]
  have coordinate (x : World) (j : ↥s) :
      (lift t b).val.symm (g.val x) (u j) = (lift s a).val.symm x j := by
    change restrict t ((lift t b).val.symm (g.val x)) (u j) =
      restrict s ((lift s a).val.symm x) j
    rw [undo_restrict,undo_restrict,h.visible]
    simp [b,w]
  refine Label.ext rfl rfl ?_
  apply Setoid.ext
  intro x y
  obtain ⟨x,rfl⟩ := g.val.surjective x
  obtain ⟨y,rfl⟩ := g.val.surjective y
  rw [rename_rel]
  conv_lhs => rw [hl]
  exact primitive_iff u v
    ((undo_outside a x y).trans ((h.rest x y).trans (undo_outside b _ _).symm))
    (coordinate x) (coordinate y) l.sign

#print axioms sends_exchange
#print axioms Sends.supported
end
end Graviterra.AlphabetPlacement
