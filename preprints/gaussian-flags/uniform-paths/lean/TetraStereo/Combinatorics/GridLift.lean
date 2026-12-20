import TetraStereo.Combinatorics.GridFlat
import TetraStereo.Combinatorics.CubeChartPaths

/-! Extend any finite bit permutation to the countable coordinate
space, preserving every spectator bit. -/
namespace Graviterra.GridMetric
open BorrowedBit SignedOrbit
noncomputable section
variable {ι : Type} [Fintype ι] (u : ι ↪ ℕ)

private def write (f : Bits ι → Bits ι) (x : World) (k : ℕ) :=
  if a : ∃ j, u j = k then f (x ∘ u) a.choose else x k

private lemma write_at (f : Bits ι → Bits ι) (x : World) (j : ι) :
    write u f x (u j) = f (x ∘ u) j := by
  have h : ∃ i, u i = u j := ⟨j,rfl⟩
  rw [write,dif_pos h,u.injective h.choose_spec]

private lemma undo (p : Equiv.Perm (Bits ι)) (x : World) :
    write u p.symm (write u p x) = x := by
  have a : write u p x ∘ u = p (x ∘ u) := funext (write_at u p x)
  funext k
  by_cases e : ∃ i, u i = k
  · obtain ⟨j,rfl⟩ := e
    rw [write_at,a,Equiv.symm_apply_apply]; rfl
  simp only [write,dif_neg e]

private lemma localWrite (p : Equiv.Perm (Bits ι)) :
    LocalMap (Finset.univ.map u) (write u p) := by
  constructor
  · intro x k hk
    exact dif_neg (fun h => hk (by obtain ⟨i,hi⟩ := h; exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩))
  intro x y e k hk
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hk
  have a : x ∘ u = y ∘ u := funext fun j => e _ (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  rw [write_at,write_at,a]

def lifted (p : Equiv.Perm (Bits ι)) : SignedOrbit.Perm :=
  ⟨⟨write u p,write u p.symm,undo u p,undo u p.symm⟩,Finset.univ.map u,
    localWrite u p, localWrite u p.symm⟩

lemma lifted_at (p : Equiv.Perm (Bits ι)) (x : World) (j : ι) :
    (lifted u p).val x (u j) = p (x ∘ u) j := write_at u p x j

lemma lifted_out (p : Equiv.Perm (Bits ι)) (x : World) {k : ℕ} (e : ∀ i, u i ≠ k) :
    (lifted u p).val x k = x k := dif_neg (not_exists.mpr e)

lemma lifted_mul (p q : Equiv.Perm (Bits ι)) : lifted u (p*q) = lifted u p * lifted u q := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  change (lifted u (p*q)).val x = (lifted u p).val ((lifted u q).val x)
  funext k
  by_cases e : ∃ i, u i = k
  · obtain ⟨j,rfl⟩ := e
    rw [lifted_at,lifted_at, show (lifted u q).val x ∘ u = q (x ∘ u) from
      funext (lifted_at u q x)]; rfl
  rw [lifted_out _ _ _ (not_exists.mp e),lifted_out _ _ _ (not_exists.mp e),
    lifted_out _ _ _ (not_exists.mp e)]

lemma lifted_positive (p : Equiv.Perm (Bits ι)) (i : ι)
    (e : ∀ x y, p x i = p y i ↔ x i = y i) :
    rename (lifted u p) (mark (u i) true 0) = mark (u i) true 0 := by
  refine Label.ext rfl rfl (Setoid.ext fun x y => ?_)
  obtain ⟨x,rfl⟩ := (lifted u p).val.surjective x
  obtain ⟨y,rfl⟩ := (lifted u p).val.surjective y
  rw [rename_rel]
  change x (u i) = y (u i) ↔ (lifted u p).val x (u i) = (lifted u p).val y (u i)
  rw [lifted_at,lifted_at,e]; rfl

private lemma mates (i : ℕ) (x y : World) :
    (matching i).r x y ↔ x = y ∨ x = BorrowedBit.gate [] i y := by
  constructor
  · intro e
    by_cases a : x i = y i
    · left; exact funext fun j => if h : j = i then h ▸ a else e j h
    right
    funext j
    by_cases g : j = i
    · subst j
      simp only [atTarget,nil]
      cases hx : x i <;> cases hy : y i <;> simp_all
    rw [off g,e j g]
  rintro (rfl|rfl) j a
  · rfl
  exact off a [] _

variable [DecidableEq ι]

lemma lifted_negative (p : Equiv.Perm (Bits ι)) (i : ι)
    (e : Function.Commute p (BorrowedBit.gate [] i)) :
    rename (lifted u p) (mark (u i) false 0) = mark (u i) false 0 := by
  have a (y : World) : (lifted u p).val (BorrowedBit.gate [] (u i) y) =
      BorrowedBit.gate [] (u i) ((lifted u p).val y) := by
    have v : BorrowedBit.gate [] (u i) y ∘ u = BorrowedBit.gate [] i (y ∘ u) := by
      funext j
      simp only [Function.comp_apply,BorrowedBit.gate,u.injective.eq_iff,nil]
    funext k
    by_cases m : ∃ j, u j = k
    · obtain ⟨j,rfl⟩ := m
      rw [lifted_at,v,e (y ∘ u)]
      simp only [BorrowedBit.gate,u.injective.eq_iff,lifted_at,nil]
    have d := not_exists.mp m
    rw [lifted_out _ _ _ d,off (Ne.symm (d i)),off (Ne.symm (d i)),lifted_out _ _ _ d]
  refine Label.ext rfl rfl (Setoid.ext fun x y => ?_)
  obtain ⟨x,rfl⟩ := (lifted u p).val.surjective x
  obtain ⟨y,rfl⟩ := (lifted u p).val.surjective y
  rw [rename_rel]
  change (matching (u i)).r x y ↔ (matching (u i)).r ((lifted u p).val x) ((lifted u p).val y)
  rw [mates,mates,← a,(lifted u p).val.injective.eq_iff,(lifted u p).val.injective.eq_iff]

#print axioms lifted_mul
#print axioms lifted_positive
#print axioms lifted_negative
end
end Graviterra.GridMetric
