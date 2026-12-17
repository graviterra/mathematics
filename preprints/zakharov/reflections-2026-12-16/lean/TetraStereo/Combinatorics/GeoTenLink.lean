import TetraStereo.Combinatorics.GeoThreeSolid

/-!
# Turning an affine chart into a checked subset of a finite model

The site list need not be nodup. We choose one index per label and
use injectivity of a unit configuration to count the chosen indices.
-/
namespace Zakharov.Ten
open Finset
open scoped Classical

theorem unit_inj {n d : ℕ} {X : Configuration (Fin n) d} (hx : UnitConfig X) :
    Function.Injective X := by
  intro i j eq
  by_contra ne
  let w : Comparison (Fin n) := {
    len := 2, left := ![i,j], mixed := ⟨0,1,ne⟩
    terms := Unit, right := fun _ => i, support := fun _ => ⟨0,rfl⟩
    coeff := fun _ => 1, mass := by simp }
  apply hx w
  intro l
  simp [Comparison.agrees,w,Fin.sum_univ_two,eq,two_mul]

private theorem encode (t : Finset ℕ) :
    ∃ s : ℕ, ∀ i, s.testBit i = true ↔ i ∈ t := by
  induction t using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a t _ ih =>
    obtain ⟨s,h⟩ := ih
    refine ⟨2^a ||| s,fun i => ?_⟩
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,h,mem_insert]
    rw [eq_comm (a:=a) (b:=i)]

abbrev Sites := List (Fin 3 → ℤ)

def Fits {n : ℕ} (X : Configuration (Fin n) 3) (sites : Sites) : Prop :=
  ∃ Y : Configuration (Fin n) 3, (∀ j, Y j ∈ sites) ∧
    ∀ l, Generated Y (fun _ => True) (fun i => X i l)

theorem selection {n : ℕ} {X : Configuration (Fin n) 3} (h : UnitConfig X)
    {sites : Sites} (mem : ∀ j, X j ∈ sites) :
    ∃ s : ℕ, s < 2^sites.length ∧
      (∀ i : ℕ, i < sites.length → s.testBit i → ∃ j, X j = sites[i]?.getD 0) ∧
      n ≤ ((List.range sites.length).filter s.testBit).length := by
  have hchoose (j : Fin n) : ∃ i : ℕ, i < sites.length ∧ X j = sites[i]?.getD 0 := by
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp (mem j)
    exact ⟨i,hi,by simp [List.getElem?_eq_getElem hi,e]⟩
  choose a ha he using hchoose
  have ai : Function.Injective a := by
    intro i j eq
    apply unit_inj h
    rw [he i,he j,eq]
  obtain ⟨m,hm⟩ := encode (univ.image a)
  let s := m % 2^sites.length
  have iffbit (i : ℕ) : s.testBit i = true ↔ i < sites.length ∧ i ∈ univ.image a := by
    simp [s,Nat.testBit_mod_two_pow,hm,and_comm]
  refine ⟨s,Nat.mod_lt _ (by positivity),?_,?_⟩
  · intro i _ hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp ((iffbit i).mp hi).2
    exact ⟨j,he j⟩
  · let l := (List.range sites.length).filter s.testBit
    have sub : univ.image a ⊆ l.toFinset := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_range.mpr (ha j),(iffbit _).mpr ⟨ha j,hi⟩⟩)
    have le := (card_le_card sub).trans l.toFinset_card_le
    simpa only [card_image_of_injective _ ai,card_univ,Fintype.card_fin] using le

def Bounded (sites : Sites) : Prop :=
  ∀ {n : ℕ} {X : Configuration (Fin n) 3}, UnitConfig X → Fits X sites → n ≤ 9

theorem certify (sites : Sites) (blocks : List ℕ)
    (upper : ∀ {s : ℕ}, s < 2^sites.length → (∀ e ∈ blocks, s &&& e ≠ e) →
      ((List.range sites.length).filter s.testBit).length ≤ 9)
    (avoid : ∀ {n : ℕ} {X : Configuration (Fin n) 3}, UnitConfig X →
      ∀ s : ℕ, (∀ i : ℕ, i < sites.length → s.testBit i → ∃ j, X j = sites[i]?.getD 0) →
        ∀ e ∈ blocks, s &&& e ≠ e) : Bounded sites := by
  rintro n X hx ⟨Y,mem,gen⟩
  have hy : UnitConfig Y := fun w hw => hx w fun l =>
    (gen l).agrees (fun _ => trivial) hw
  obtain ⟨s,sm,hs,le⟩ := selection hy mem
  exact le.trans (upper sm (avoid hy s hs))

assert_kernel_only unit_inj
assert_kernel_only selection
assert_kernel_only certify
end Zakharov.Ten
