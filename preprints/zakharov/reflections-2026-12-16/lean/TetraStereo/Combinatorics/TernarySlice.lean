import TetraStereo.Combinatorics.TernaryThird

/-! # Exhausting a three-residue budget confines every label to a line -/
namespace Zakharov.Lattice.Ternary
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {α ι : Type} [Fintype ι]
  {v : ι → Pt} {pat : Pt → Finset α} {good : Pt → Prop}
  {x y : Pt} {C D : Finset α}

noncomputable def total (v : ι → Pt) (good : Pt → Prop) (pat : Pt → Finset α)
    (C : Finset α) := pool good pat C ∪ (labels v pat C).image (old v)

def Apart (v : ι → Pt) (pat : Pt → Finset α) (C : Finset α) : Prop :=
  ∀ x y : Pt, x ≠ y → ∃ h : Pt → ℤ, Slice h ∧ h x = 0 ∧ h y = 0 ∧
    ∃ i ∈ labels v pat C, h (v i) ≠ 0

theorem exhaust (cl : Steps v good pat) {h : Pt → ℤ} (hf : Slice h)
    (sat : total v good pat C ⊆ layer good pat C h)
    (gx : good x) (sx : C ⊆ pat x) (rx : point 3 x ∈ total v good pat C) : h x = 0 := by
  by_contra bad
  let P (n : ℕ) := ∃ u, good u ∧ C ⊆ pat u ∧ point 3 u ∈ total v good pat C ∧
    h u ≠ 0 ∧ (h u).natAbs = n
  have exs : ∃ n, P n := ⟨_,x,gx,sx,rx,bad,rfl⟩
  obtain ⟨u,gu,su,ru,nu,eq⟩ := Nat.find_spec exs
  obtain ⟨a,ga,pa,ha,e⟩ := mem_layer.mp (sat ru)
  have dif : u ≠ a := fun t => nu (t.symm ▸ ha)
  obtain ⟨b,gb,pb,tb,_⟩ := cl gu ga dif e.symm
  rw [pa,inter_eq_right.mpr su] at pb
  have d := hf tb
  have l := Nat.find_min' exs (show P (h b).natAbs from
    ⟨b,gb,pb.ge,mem_union_left _ (mem_pool.mpr ⟨b,gb,pb,rfl⟩),by omega,rfl⟩)
  omega

theorem isolated (cl : Steps v good pat) (gv : ∀ i, good (v i))
    (small : (total v good pat C).card < (labels v pat C).card)
    (cap : (labels v pat C).card ≤ 4)
    (off : (labels v pat C).card = 4 → Apart v pat C)
    (gx : good x) (gy : good y) (ex : pat x = C) (ey : C ⊆ pat y)
    (e : point 3 x = point 3 y) : x = y := by
  by_contra ne
  have sat (h : Pt → ℤ) (hf : Slice h) (hx : h x = 0) (hy : h y = 0) :
      3 ≤ (total v good pat C).card ∧ total v good pat C ⊆ layer good pat C h := by
    have sub : layer good pat C h ⊆ total v good pat C := by
      intro r hr
      obtain ⟨u,gu,pu,_,er⟩ := mem_layer.mp hr
      exact mem_union_left _ (mem_pool.mpr ⟨u,gu,pu,er⟩)
    have b : 3 ≤ (layer good pat C h).card := three_layer cl hf gx gy ex ey ne e hx hy
    have c := card_le_card sub
    exact ⟨b.trans c,(eq_of_subset_of_card_le sub (by omega)).ge⟩
  have k := (sat (fun _ => 0) (by intro a b c _;simp) rfl rfl).1
  obtain ⟨h,hf,hx,hy,i,hi,nz⟩ := off (by omega) x y ne
  exact nz (exhaust cl hf (sat h hf hx hy).2 (gv i) (mem_labels.mp hi)
    (mem_union_right _ (mem_image_of_mem (old v) hi)))

assert_kernel_only exhaust
assert_kernel_only isolated
end Zakharov.Lattice.Ternary
