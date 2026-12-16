import TetraStereo.Combinatorics.ShortLastGap

/-!
# Equality in the gap estimate

Split the weighted tetrahedral cover into two parts. In the layer z = 1,
the three lines of length three and the three midpoint tickets each
contribute once. Each site of this layer is counted twice. Thus their
combined contribution is even, strictly below the nominal cost of 39.
-/
namespace Zakharov.Last
open Cover Ten Finset
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

private def layer : List Ticket := [
  ⟨0,1,1,![0,1,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![1,0,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![1,1,1],![![],![],![]],[![]]⟩,
  ⟨1,1,1,![0,0,1],![![0],![1],![0]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,0,1],![![1],![0],![0]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,2,1],![![1],![-1],![0]],[![0],![1],![2]]⟩]

private def rest : List Ticket := [
  ⟨0,1,1,![1,1,0],![![],![],![]],[![]]⟩,
  ⟨1,1,1,![0,0,2],![![0],![1],![-1]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,0,2],![![1],![0],![-1]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,1,0],![![0],![0],![1]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,1,0],![![1],![0],![0]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,1,2],![![1],![0],![-1]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,2,0],![![1],![-1],![0]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![1,0,0],![![0],![0],![1]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![1,0,0],![![0],![1],![0]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![1,0,2],![![0],![1],![-1]],[![0],![1],![2]]⟩,
  ⟨2,2,-1,![0,0,0],![![0,0],![0,1],![1,0]],[![0,0],![-1,0],![-2,0],![-3,0],![0,-1],![-1,-1],![-2,-1],![0,-2],![-1,-2],![0,-3]]⟩,
  ⟨2,2,-1,![0,0,0],![![0,1],![0,0],![1,0]],[![0,0],![-1,0],![-2,0],![-3,0],![0,-1],![-1,-1],![-2,-1],![0,-2],![-1,-2],![0,-3]]⟩,
  ⟨2,2,-1,![0,0,0],![![0,1],![1,0],![0,0]],[![0,0],![-1,0],![-2,0],![-3,0],![0,-1],![-1,-1],![-2,-1],![0,-2],![-1,-2],![0,-3]]⟩,
  ⟨2,2,-1,![0,0,-3],![![0,1],![1,0],![-1,-1]],[![0,0],![-1,0],![-2,0],![-3,0],![0,-1],![-1,-1],![-2,-1],![0,-2],![-1,-2],![0,-3]]⟩]

private theorem layer_cover : model7.all (fun p => decide
    (weight p layer + weight p rest = 6 ∧ weight p layer % 2 = 0)) = true := by
  decide +kernel

variable {n t p : ℕ}

theorem layer_bound {b : Fin 3 → Row (Fin n)} (hg : Flats b)
    (hf : Fits (fun i l => b l i) model7) : 3*n ≤ 61 + 4*L 4 := by
  obtain ⟨Y,mem,gen⟩ := hf
  have small : (∑ i, weight (Y i) layer) ≤ 39 :=
    hg.total gen layer (by decide +kernel)
  have big := hg.total gen rest (by decide +kernel)
  have eq : cost (L 4) rest = 85 + 8*L 4 := by
    simp [cost,rest,Ticket.cost,Ticket.cap]
    omega
  rw [eq] at big
  have inc (i : Fin n) : weight (Y i) layer + weight (Y i) rest = 6 ∧
      weight (Y i) layer % 2 = 0 :=
    of_decide_eq_true (List.all_eq_true.mp layer_cover _ (mem i))
  have total : (∑ i, weight (Y i) layer) + (∑ i, weight (Y i) rest) = n*6 := by
    rw [← sum_add_distrib, sum_congr rfl (fun i _ => (inc i).1)]
    simp
  have he : 2 ∣ ∑ i, weight (Y i) layer :=
    Finset.dvd_sum fun i _ => Nat.dvd_of_mod_eq_zero (inc i).2
  omega

theorem Profile.six (h : Profile n t) (hd : 2 * L 4 + 6 ≤ n) (hn : 48 ≤ n) :
    t = 3 ∧ L 4 = 21 ∧ n = 48 ∧
      ∃ b : Fin 3 → Row (Fin n), Full b ∧ Flats b ∧ Fits (fun i l => b l i) model7 := by
  rcases h with ⟨_,h⟩|⟨ht,h|⟨b,hb,hg,hc⟩⟩
  · omega
  · omega
  · rcases spatial_window hg hc (by omega) (by omega) with ⟨_,h⟩|⟨fit,_⟩|⟨_,h⟩
    · omega
    · have := layer_bound hg fit
      exact ⟨ht,by omega,by omega,b,hb,hg,fit⟩
    · omega

theorem six [Fact p.Prime] (hp : 2^1048576 < p)
    (h : min (L 5) (weak p 5) + 6 ≤ max (L 5) (weak p 5)) :
    L 4 = 21 ∧ ((L 5 = 42 ∧ weak p 5 = 48) ∨ (L 5 = 48 ∧ weak p 5 = 42)) := by
  have s := five_lower hp
  have b : 2 * L 4 ≤ L 5 := dimension_step 4
  have e := edel
  rcases lt_or_ge (L 5) (weak p 5) with lt|ge
  · obtain ⟨_,hX⟩ := weakAttained (Fact.out : p.Prime) 5
    letI : Nontrivial (Fin (weak p 5)) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨_,ht⟩ := (up hp lt hX).profile
    obtain ⟨_,h4,hn,_⟩ := ht.six (by omega) (by omega)
    exact ⟨h4,.inl ⟨by omega,hn⟩⟩
  · obtain ⟨_,hX⟩ := lAttained 5
    letI : Nontrivial (Fin (L 5)) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨_,ht⟩ := (down hp (by omega) hX).profile
    obtain ⟨_,h4,hn,_⟩ := ht.six (by omega) (by omega)
    exact ⟨h4,.inr ⟨hn,by omega⟩⟩

assert_kernel_only layer_bound
assert_kernel_only Profile.six
assert_kernel_only six
#print axioms Zakharov.Last.six
end Zakharov.Last
