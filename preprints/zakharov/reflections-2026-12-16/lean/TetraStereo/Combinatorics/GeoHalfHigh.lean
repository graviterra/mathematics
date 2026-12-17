import TetraStereo.Combinatorics.GeoHalfHighTable
import TetraStereo.Combinatorics.GeoHalfLine

/-!
# Excluding normalized half-lattice widths 5 through 10

Two horizontal sections cut the set into a vertical or diagonal
strip narrower than its assumed minimal width.
-/
namespace Zakharov.Slice
open High
variable {n : ℕ} {x y : Row (Fin n)} {o t : Fin n}

private theorem actual_cut (F : High.Frame) (bands : Bands x y)
    (hx : F.X = x o) (hy : F.Y = y o)
    (ht : F.topX = x t) (hu : F.topY = y t)
    {c : Cut} (hc : F.valid c) :
    ∃ i : Fin 2, F.meets c (c.base + (i.val:ℤ)) ∧ ∀ j,
      F.above c (c.base + (i.val:ℤ)) (x j) (y j) ∧
      F.below c (c.base + (i.val:ℤ)) (x j) (y j) := by
  have bot : y o < 2*c.k := by rw [←hy]; exact hc.1
  have top : 2*c.k < y t := by rw [←hu]; exact hc.2.1
  obtain ⟨a,ha⟩ := bands c.k ⟨o,bot⟩ ⟨t,top⟩
  have hit : F.meets c a := by
    have eq : F.w = y t - y o := by rw [←hu,←hy,High.Frame.topY]; ring
    rw [High.Frame.meets,High.Frame.cross,hx,ht,hy,hu,eq]
    exact ha o t bot.le top.le
  obtain ⟨i,rfl⟩ := F.possibilities hc a hit
  refine ⟨i,hit,fun j => ?_⟩
  rw [High.Frame.above,High.Frame.below,hx,ht,hy,hu]
  exact ⟨⟨fun h => (ha j t h top.le).1,fun h => (ha o j bot.le h).1⟩,
    ⟨fun h => (ha j t h top.le).2,fun h => (ha o j bot.le h).2⟩⟩

theorem half_high (bands : Bands x y) (range : ∀ i, y o ≤ y i ∧ y i ≤ y t)
    (origin : 0 ≤ x o ∧ x o ≤ 1 ∧ 0 ≤ y o ∧ y o ≤ 1)
    {w : ℤ} (width : y t = y o + w)
    (dx : 0 ≤ 2*(x t-x o)) (half : 2*(x t-x o) ≤ w)
    (short : w ≤ 10) (minX : ∃ i j, w ≤ x j-x i)
    (minY : ∃ i j, w ≤ (y j-x j)-(y i-x i)) : w ≤ 4 := by
  by_contra! high
  let F : High.Frame := ⟨x o,y o,x t-x o,w⟩
  have ht : F.topX = x t := by simp [High.Frame.topX,F]
  have hu : F.topY = y t := width.symm
  obtain ⟨p,hp⟩ := certified (x o) (y o) (x t-x o) w origin ⟨high,short⟩ ⟨dx,half⟩
  change F.accepts p at hp
  obtain ⟨i,li,left⟩ := actual_cut F bands rfl rfl ht hu hp.1
  obtain ⟨j,rj,right⟩ := actual_cut F bands rfl rfl ht hu hp.2.1
  have slim (u) : F.lead (p.goal i j) (y u) ≤ x u ∧
      x u < F.lead (p.goal i j) (y u) + w :=
    F.narrow hp short i j li rj (x u) (y u)
      ⟨(range u).1,(range u).2.trans_eq hu.symm⟩
      (left u).1 (left u).2 (right u).1 (right u).2
  cases he : (p.goal i j).flip with
  | false =>
    obtain ⟨a,b,big⟩ := minX
    have A := slim a
    have B := slim b
    simp [High.Frame.lead,he] at A B
    omega
  | true =>
    obtain ⟨a,b,big⟩ := minY
    have A := slim a
    have B := slim b
    simp [High.Frame.lead,he,F] at A B
    omega

theorem HalfHollow.high (h : HalfHollow ![x,y]) (range : ∀ i, y o ≤ y i ∧ y i ≤ y t)
    (origin : 0 ≤ x o ∧ x o ≤ 1 ∧ 0 ≤ y o ∧ y o ≤ 1)
    {w : ℤ} (width : y t = y o + w)
    (dx : 0 ≤ 2*(x t-x o)) (half : 2*(x t-x o) ≤ w)
    (minX : ∃ i j, w ≤ x j-x i)
    (minY : ∃ i j, w ≤ (y j-x j)-(y i-x i)) : w ≤ 4 :=
  half_high (half_line h) range origin width dx half
    (short_width (half_line h) range width dx half minX) minX minY

assert_kernel_only half_high
assert_kernel_only HalfHollow.high
end Zakharov.Slice
