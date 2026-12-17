import TetraStereo.Combinatorics.TernaryStars

/-! # A collision generates three residue classes on an affine slice -/
namespace Zakharov.Lattice.Ternary
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {α ι : Type} 
  {v : ι → Pt} {pat : Pt → Finset α} {good : Pt → Prop}
  {x y : Pt} {C D : Finset α}

def Third (x y z : Pt) : Prop := ∀ j, x j + 2 * y j = 3 * z j

def Slice (h : Pt → ℤ) : Prop := ∀ {x y z}, Third x y z → h x + 2 * h y = 3 * h z

def Steps (v : ι → Pt) (good : Pt → Prop) (pat : Pt → Finset α) : Prop :=
  ∀ {x y}, good x → good y → x ≠ y → point 3 x = point 3 y →
    ∃ z, good z ∧ pat z = pat x ∩ pat y ∧ Third x y z ∧ ∀ i, z ≠ v i

noncomputable def layer (good : Pt → Prop) (pat : Pt → Finset α)
    (C : Finset α) (h : Pt → ℤ) :=
  (univ : Finset Res).filter fun r => ∃ x, good x ∧ pat x = C ∧ h x = 0 ∧ point 3 x = r

variable {h : Pt → ℤ} {z w : Pt}

@[simp] theorem mem_layer {r : Res} :
    r ∈ layer good pat C h ↔ ∃ a, good a ∧ pat a = C ∧ h a = 0 ∧ point 3 a = r := by
  simp [layer]

theorem Third.different (a : Third x y z) (b : Third y x w) (ne : x ≠ y) : z ≠ w := by
  rintro rfl
  exact ne (funext fun j => by have := a j; have := b j; omega)

theorem Third.distinct (a : Third x y z) (b : Third y x w)
    (e : point 3 x = point 3 y) (ne : point 3 x ≠ point 3 z) :
    point 3 x ≠ point 3 w ∧ point 3 z ≠ point 3 w := by
  have key (j) : point 3 z j + point 3 w j = point 3 x j + point 3 x j := by
    rw [e]
    have d : z j + w j = x j + y j := by have := a j;have := b j;omega
    have eq := congrArg (fun k : ℤ => (k : ZMod 3)) d
    simp only [Int.cast_add] at eq
    change point 3 z j + point 3 w j = point 3 x j + point 3 y j at eq
    rwa [e] at eq
  constructor
  · intro f
    apply ne
    funext j
    have r := key j
    rw [←f] at r
    exact (add_right_cancel r).symm
  · intro f
    apply ne
    funext j
    have r := key j
    rw [←f] at r
    exact (show ∀ p q : ZMod 3, p+p=q+q → q=p by decide) _ _ r

theorem three_layer (cl : Steps v good pat) (hf : Slice h) (gx : good x) (gy : good y)
    (ex : pat x = C) (ey : C ⊆ pat y) (ne : x ≠ y) (e : point 3 x = point 3 y)
    (hx : h x = 0) (hy : h y = 0) : 3 ≤ (layer good pat C h).card := by
  obtain ⟨j,nj⟩ : ∃ j, x j ≠ y j := Function.ne_iff.mp ne
  let P (n : ℕ) := ∃ u, good u ∧ C ⊆ pat u ∧ point 3 x = point 3 u ∧
    h u = 0 ∧ x j ≠ u j ∧ (x j - u j).natAbs = n
  have exs : ∃ n, P n := ⟨_,y,gy,ey,e,hy,nj,rfl⟩
  obtain ⟨u,gu,su,eu,hu,nu,eq⟩ := Nat.find_spec exs
  have dif : x ≠ u := fun t => nu (t ▸ rfl)
  obtain ⟨a,ga,pa,ta,_⟩ := cl gx gu dif eu
  obtain ⟨b,gb,pb,tb,_⟩ := cl gu gx dif.symm eu.symm
  rw [ex,inter_eq_left.mpr su] at pa
  rw [ex,inter_eq_right.mpr su] at pb
  have ha : h a = 0 := by have := hf ta;omega
  have hb : h b = 0 := by have := hf tb;omega
  have neq : point 3 x ≠ point 3 a := by
    intro same
    have tj := ta j
    have l := Nat.find_min' exs (show P (x j - a j).natAbs from
      ⟨a,ga,pa.ge,same,ha,by omega,rfl⟩)
    omega
  obtain ⟨f,g⟩ := ta.distinct tb eu neq
  have sub : {point 3 x,point 3 a,point 3 b} ⊆ layer good pat C h := by
    simp only [insert_subset_iff,singleton_subset_iff,mem_layer]
    exact ⟨⟨x,gx,ex,hx,rfl⟩,⟨a,ga,pa,ha,rfl⟩,⟨b,gb,pb,hb,rfl⟩⟩
  simpa [neq,f,g] using card_le_card sub

assert_kernel_only Third.different
assert_kernel_only Third.distinct
assert_kernel_only three_layer
end Zakharov.Lattice.Ternary
