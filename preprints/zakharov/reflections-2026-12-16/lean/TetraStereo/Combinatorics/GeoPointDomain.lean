import TetraStereo.Combinatorics.GeoTinyDomain
import TetraStereo.Combinatorics.GeoPointMask
import TetraStereo.Combinatorics.GeoPointGap

/-!
# At most four heights over each horizontal site

The reference triangle may now depend on the site being tested. This
strengthens the individual column bound while leaving the prior global
height normalization unchanged.
-/
namespace Zakharov.Slice
open Family Finset
variable {m : ℕ} {b : Fin 3 → Row (Fin m)}

def Tight (b : Fin 3 → Row (Fin m)) :=
  ∀ r s, b 0 r = b 0 s → b 1 r = b 1 s → |b 2 r - b 2 s| ≤ 3

theorem tight_card (f : Tight b)
    (size : (footprint b).card ≤ 16)
    (inj : Function.Injective (fun i l => b l i)) : m ≤ 64 := by
  let code (i : Fin m) : ↥(footprint b) × Fin 4 :=
    (⟨(b 0 i,b 1 i),mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩,⟨(b 2 i % 4).toNat,by omega⟩)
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


def PointTest :=
  ∀ {r : ℕ}, 9 ≤ r → r ≤ 64 → ∀ c : Fin 3 → Row (Fin r),
    Function.Injective (fun i l => c l i) → Short c → Tight c →
    Full c → HollowImage c → ¬ Narrow c → ¬ ThreeLayers c → solved c

theorem point_test (test : PointTest) : ShortTest := by
  intro r lo _ c inj bounds hf ho narrow layers
  obtain ⟨k,ne,mem⟩ := bounds.1
  by_cases sol : solved c
  · exact sol
  have thin : Tight c := by
    intro i j hx hy
    refine point_gap ho (tiny_minor k ne mem) (fun s => ?_) hx hy
    apply (point_mask k ne mem s).resolve_left
    rintro ⟨M,ok,h⟩
    exact sol (M.pull ok (first_strip (M.full ok hf) (M.hollow ok ho) h))
  exact test lo (tight_card thin (tiny_card k ne mem) inj) c inj bounds thin hf ho narrow layers

assert_kernel_only tight_card
assert_kernel_only point_test
end Zakharov.Slice
