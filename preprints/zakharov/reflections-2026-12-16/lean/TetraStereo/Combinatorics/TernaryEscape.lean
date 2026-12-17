import TetraStereo.Combinatorics.TernaryThin

/-! # A child with one strict option brings an extra residue -/
namespace Zakharov.Lattice.Ternary
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {α ι : Type} [Fintype α] [Fintype ι]
  {v : ι → Pt} {pat : Pt → Finset α} {good : Pt → Prop}
  {x y : Pt} {C D : Finset α}
variable {p : ι → ι} {i j : ι} {S : Finset ι}

omit [Fintype α] [Fintype ι] in
theorem escape (cl : Steps v good pat) (gx : good x) (gy : good y)
    (ne : x ≠ y) (e : point 3 x = point 3 y) :
    ∃ z, Inside v good pat (pat x ∩ pat y) z ∧ point 3 x ≠ point 3 z := by
  obtain ⟨j,nj⟩ : ∃ j, x j ≠ y j := Function.ne_iff.mp ne
  let P (n : ℕ) := ∃ u, good u ∧ pat x ∩ pat u = pat x ∩ pat y ∧ point 3 x = point 3 u ∧
    x j ≠ u j ∧ (x j - u j).natAbs = n
  have exs : ∃ n, P n := ⟨_,y,gy,rfl,e,nj,rfl⟩
  obtain ⟨u,gu,su,eu,nu,eq⟩ := Nat.find_spec exs
  have dif : x ≠ u := fun t => nu (t ▸ rfl)
  obtain ⟨a,ga,pa,ta,na⟩ := cl gx gu dif eu
  refine ⟨a,⟨ga,pa.trans su,na⟩,?_⟩
  intro same
  have tj := ta j
  have h : pat x ∩ pat a = pat x ∩ pat y := by
    rw [pa,su,←inter_assoc,inter_self]
  have l := Nat.find_min' exs (show P (x j - a j).natAbs from
    ⟨a,ga,h,same,by omega,rfl⟩)
  omega

theorem Thin.extra (t : Thin v good pat C) (hp : Rooted v p) (inj : Function.Injective v)
    (si : i ∈ S) (ki : p i ≠ i) (one : Alone good pat (edge v pat p i) C)
    (strict : edge v pat p i ≠ C) :
    3 ≤ (bank good pat C ∩ S.biUnion (menu v good pat p)).card := by
  obtain ⟨_,same,_⟩ := shortage t.cl t.gv t.small t.cap t.off t.base.1
  obtain ⟨z,⟨gz,pz,nz⟩,diff⟩ := escape t.cl (t.gv i) (t.gv (p i)) (inj.ne ki.symm) (hp i).2.symm
  change pat z = edge v pat p i at pz
  have fresh_z : point 3 z ∉ univ.image (old v) := by
    intro m
    obtain ⟨j,_,e⟩ := mem_image.mp m
    obtain ⟨D,hd,sd⟩ := Hit.minimal (show Hit good pat (pat z ∩ pat (v j)) from
      ⟨_,_,gz,t.gv _,nz j,e.symm,rfl⟩)
    obtain ⟨u,w⟩ := subset_inter_iff.mp sd
    have dc := one.2.2 _ hd (pz ▸ u)
    subst D
    exact diff ((same i (mem_labels.mpr (subset_inter_iff.mp one.2.1).1)
      j (mem_labels.mpr w)).trans e)
  have no : point 3 z ∉ fresh v good pat C := by
    intro m
    obtain ⟨u,gu,pu,eq⟩ := mem_pool.mp (mem_sdiff.mp m).1
    have uz := t.unique gu gz pu eq
    exact strict (pz.symm.trans (uz ▸ pu))
  have inc : insert (point 3 z) (fresh v good pat C) ⊆
      bank good pat C ∩ S.biUnion (menu v good pat p) := by
    refine insert_subset_iff.mpr ⟨?_,fresh_bank t.base
      (mem_inter.mpr ⟨si,mem_kids_iff.mpr ⟨ki,one.2.1⟩⟩)⟩
    exact mem_inter.mpr ⟨mem_bank.mpr ⟨_,gz,pz.symm ▸ one,rfl⟩,
      mem_biUnion.mpr ⟨i,si,mem_menu.mpr ⟨fresh_z,z,gz,pz.le,rfl⟩⟩⟩
  have n := card_le_card inc
  rw [card_insert_of_notMem no] at n
  exact (Nat.succ_le_succ t.two).trans n

assert_kernel_only escape
assert_kernel_only Thin.extra
end Zakharov.Lattice.Ternary
