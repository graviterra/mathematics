import TetraStereo.Combinatorics.GeoFaceLocal
import TetraStereo.Combinatorics.GeoFaceCheck

/-! A compatible triple of actual side rows supplies the three
edges required by the previously verified matrix exclusion. -/
namespace Zakharov.Face
open Prepared Spokes

theorem edges {n key m a : ℕ} {G : Graph} (f : Layers n m key) (eq : a = f.apex)
    (hn : 43 ≤ n)
    (ok : covers G (2*(43-m-a))
      (fastSmall (sideAB key) a ||| large m a (sideAB key))
      (fastSmall (sideBC key) a ||| large m a (sideBC key))
      (fastSmall (sideCA key) a ||| large m a (sideCA key)) = true) :
    Nonempty (Extension n m a G) := by
  subst a
  obtain ⟨ap,i,j,k,a,b,c,hm,_,hi,hj,hk,ab,bc,ca,total⟩ := f
  dsimp only at ok ⊢
  simp only [covers,Bool.and_eq_true] at ok
  have p := row_bit hm hi hj ab
  have q := row_bit hm hj hk bc
  have r := row_bit hm hk hi ca
  have A := above p
  have B := above q
  have C := above r
  have cut : 2*(43-m-ap) ≤ H i j a + H j k b + H k i c := by
    unfold H
    omega
  obtain ⟨u,hu,e⟩ := yields ok.1.1 hi hj p (by omega)
  obtain ⟨v,hv,g⟩ := yields ok.1.2 hj hk q (by omega)
  obtain ⟨w,hw,t⟩ := yields ok.2 hk hi r (by omega)
  have idx (l : ℕ) : Index (l/5) (l%5) = l := Nat.div_add_mod l 5
  refine ⟨⟨a,b,c,i/5,i%5,j/5,j%5,k/5,k%5,u,v,w,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · unfold s at total; omega
  · simpa only [idx] using e
  · simpa only [idx] using g
  · simpa only [idx] using t
  · unfold H s at hu; unfold weight; omega
  · unfold H s at hv; unfold weight; omega
  · unfold H s at hw; unfold weight; omega

def Anchor (key : ℕ) := ∃ rs ∈ groups, key ∈ keys rs

theorem extend_of_batches (pass : groups.all batch = true) {key n : ℕ}
    (h : Anchor key) (f : Layers n (population key) key) (hn : 43 ≤ n) :
    ∃ G, tables (population key) f.apex G ∧ Nonempty (Extension n (population key) f.apex G) := by
  obtain ⟨rs,hg,hk⟩ := h
  have hp : batch rs = true := List.all_eq_true.mp pass _ hg
  rw [batch,Bool.and_eq_true] at hp
  obtain ⟨r,hr,hk'⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp hp.1 _ hk) _ (List.mem_range.mpr f.upper))
  simp only [Bool.and_eq_true,beq_iff_eq] at hk'
  have ok := List.all_eq_true.mp hp.2 _ hr
  unfold preparation at ok
  rw [hk'.1.1,hk'.1.2,hk'.2] at ok
  refine ⟨r.graph, ⟨r,List.mem_flatten.mpr ⟨_,hg,hr⟩,hk'.1.2,hk'.2,rfl⟩,?_⟩
  exact edges f rfl hn ok

assert_kernel_only extend_of_batches
end Zakharov.Face
