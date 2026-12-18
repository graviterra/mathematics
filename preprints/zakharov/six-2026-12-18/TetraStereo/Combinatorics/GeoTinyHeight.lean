import TetraStereo.Combinatorics.GeoTinyGap
import TetraStereo.Combinatorics.GeoTinySlope

/-!
# A twelve-level integral lift

A single integral shear puts all heights in [0,11]. Labels over one
projected site can differ by at most seven. The shear leaves all planar
information intact.
-/
namespace Zakharov.Slice
open Family Finset
variable {m : ℕ} {b : Fin 3 → Row (Fin m)} {o i j : Fin m} {u v : ℤ}

def Fibers (b : Fin 3 → Row (Fin m)) :=
  ∀ r s, b 0 r = b 0 s → b 1 r = b 1 s → |b 2 r - b 2 s| ≤ 7

theorem short_column (ho : HollowImage b)
    (h : InteriorTriangle b o i j u v)
    (pos : 0 < minor b o i j) : Fibers b := by
  intro r s hx hy
  have e := tiny_pair ho h r s
  have eq : residual b o i j r - residual b o i j s =
      minor b o i j * (b 2 r - b 2 s) := by
    unfold residual minor delta
    rw [hx,hy]
    ring
  rw [eq,abs_mul,abs_of_pos pos,mul_comm 7] at e
  exact le_of_mul_le_mul_left e pos

theorem short_shear (ho : HollowImage b) (diam : ∀ r s, |b 0 r-b 0 s| + |b 1 r-b 1 s| ≤ 9)
    (h : InteriorTriangle b o i j u v)
    (pos : 0 < minor b o i j) :
    ∃ M : Move, M.ok ∧ (∀ r, M.rows b 0 r = b 0 r ∧ M.rows b 1 r = b 1 r) ∧
      (∀ r, 0 ≤ M.rows b 2 r ∧ M.rows b 2 r ≤ 11) := by
  let A := delta b o i 2 * delta b o j 1 - delta b o j 2 * delta b o i 1
  let B := delta b o j 2 * delta b o i 0 - delta b o i 2 * delta b o j 0
  apply column_normal diam o (A:=A) (B:=B) pos
  intro r s
  have eq : minor b o i j*delta b s r 2 - A*delta b s r 0 - B*delta b s r 1 =
      residual b o i j r - residual b o i j s := by
    unfold A B residual minor delta
    ring
  rw [eq]
  exact tiny_pair ho h r s

def footprint (b : Fin 3 → Row (Fin m)) :=
  univ.image (fun i => (b 0 i,b 1 i))

theorem short_card (f : Fibers b)
    (size : (footprint b).card ≤ 16)
    (inj : Function.Injective (fun i l => b l i)) : m ≤ 128 := by
  let code (i : Fin m) : ↥(footprint b) × Fin 8 :=
    (⟨(b 0 i,b 1 i),mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩,⟨(b 2 i % 8).toNat,by omega⟩)
  have one : Function.Injective code := by
    intro r s eq
    have e := congrArg (fun p => p.1.val) eq
    have hx : b 0 r = b 0 s := congrArg Prod.fst e
    have hy : b 1 r = b 1 s := congrArg Prod.snd e
    have hz : b 2 r = b 2 s := by
      have t := congrArg (fun p => p.2.val) eq
      dsimp only [code] at t
      have le := abs_le.mp (f r s hx hy)
      omega
    apply inj
    funext l
    fin_cases l
    · exact hx
    · exact hy
    · exact hz
  have le := Fintype.card_le_of_injective code one
  simp only [Fintype.card_fin,Fintype.card_prod,Fintype.card_coe] at le
  omega

assert_kernel_only short_column
assert_kernel_only short_shear
assert_kernel_only short_card
end Zakharov.Slice
