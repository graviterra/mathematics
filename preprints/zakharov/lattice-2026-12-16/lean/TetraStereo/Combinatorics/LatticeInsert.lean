import TetraStereo.Combinatorics.LatticePeak

/-! # Inserting a lattice site from a maximal support

A zero sum that uses the extra label defines an integral average. Replace
every copy of that label by its original positive representation. The
support can only grow, so maximality keeps it inside the original set.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {p n : ℕ} {b : Fin 5 → Row (Fin n)} {S : Finset (Fin n)} {z : Fin 5 → ℤ}

def extend (v : Fin n → Space p 5) (q : Space p 5) (i : Option (Fin n)) :=
  i.elim q v

theorem outside [Fact p.Prime] (peak : Peak b S) (rep : Represents b S z)
    (hv : Hollow p (reduce p (fun i j => b j i))) {i : Fin n} (hi : i ∉ S) :
    Safe (extend (reduce p (fun i j => b j i)) (fun j => (z j : ZMod p))) (some i) := by
  intro a ha s hs t
  by_cases hit : ∃ u, a u = none
  · obtain ⟨θ,nn,mem,tot,eq⟩ := rep
    obtain ⟨w,nw,pos,mass,int⟩ := ShortTarget.multiplicities a (Fact.out : p.Prime).pos
    have hp := (pos none).mpr hit
    have hp' := (pos (some i)).mpr ⟨s,hs⟩
    let f (k) := w (some k) + w none * θ k
    have nnf (k) : 0 ≤ f k := add_nonneg (nw _) (mul_nonneg hp.le (nn _))
    let T := univ.filter (fun k => 0 < f k)
    have inc : S ⊆ T := fun k hk =>
      mem_filter.mpr ⟨mem_univ _,add_pos_of_nonneg_of_pos (nw _) (mul_pos hp ((mem k).mp hk))⟩
    have hT : i ∈ T := mem_filter.mpr ⟨mem_univ _,
      add_pos_of_pos_of_nonneg hp' (mul_nonneg hp.le (nn _))⟩
    exfalso
    apply hi
    suffices T = S by rwa [← this]
    apply peak.2 T inc
    have vals (j : Fin 5) : ∃ k : ℤ, ∑ i, f i * (b j i : ℝ) = (k : ℝ) := by
      let r (x : Option (Fin n)) := x.elim (z j) (b j)
      have div : (p:ℤ) ∣ ∑ i, r (a i) := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        rw [Int.cast_sum]
        have e (x : Option (Fin n)) : (r x : ZMod p) =
            extend (reduce p (fun i l => b l i)) (fun l => (z l : ZMod p)) x j := by
          cases x <;> rfl
        simpa only [e,sum_apply,Pi.zero_apply] using congrFun ha j
      obtain ⟨k,hk⟩ := int r div
      refine ⟨k,?_⟩
      rw [Fintype.sum_option] at hk
      simp only [f,add_mul,mul_assoc,sum_add_distrib,←mul_sum,eq]
      exact (add_comm _ _).trans hk
    choose y hy using vals
    refine ⟨y,f,nnf,fun k => by simp [T],?_,hy⟩
    rw [Fintype.sum_option] at mass
    simp only [f,sum_add_distrib,←mul_sum,tot,mul_one,add_comm _ (w none),mass]
  · push_neg at hit
    have all (j) : ∃ x, a j = some x := Option.ne_none_iff_exists'.mp (hit j)
    choose g hg using all
    simp only [hg,extend,Option.elim] at ha
    rw [hg] at hs
    rw [hg,hv g ha t s,hs]

theorem cut {v : Fin n → Space p 5} {q : Space p 5} {w : Option (Fin n) → ZMod p}
    (hw : Kills (extend v q) w 5) (hz : ∀ i, i ∉ S → w (some i) = 0)
    (r : Fin 4 → Fin 5) (j : Fin 5) :
    Kills (fun i : ↥S => fun l => v i.val (r l))
      (fun i => w (some i.val) * (v i.val j - q j)) 4 := by
  intro l hl
  let L := l.map r
  have a := hw (j :: L) (by simp [L]; omega)
  have c := hw L (by simp [L]; omega)
  rw [Fintype.sum_option] at a c
  let f (i) := w (some i) * (v i j - q j) * mon L (v i)
  have hsum : ∑ i : ↥S, f i.val = ∑ i, f i :=
    on_support S f (fun i hi => by simp [f,hz i hi])
  have h0 : ∑ i, f i = 0 := by
    simp only [f,mul_sub,sub_mul,mul_assoc,sum_sub_distrib, mul_left_comm _ (q j),←mul_sum]
    simp only [mon,List.map_cons,List.prod_cons,extend,Option.elim] at a c ⊢
    linear_combination a - q j * c
  simpa [f,mon,L,List.map_map,Function.comp_def] using hsum.trans h0

assert_kernel_only outside
assert_kernel_only cut
end Zakharov.Lattice
