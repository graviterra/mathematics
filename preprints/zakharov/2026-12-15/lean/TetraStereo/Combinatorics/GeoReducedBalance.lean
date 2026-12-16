import TetraStereo.Combinatorics.GeoReduced
import TetraStereo.Combinatorics.GeoReducedCert

/-!
# From a certified mask to a comparison on every occupied label

For a site with barycentric coordinates (x,y,z) use three copies of the
label and x,y,z copies of the corresponding vertex corrections. This
works on an arbitrary number of repeated labels at each site.
-/
namespace Zakharov.Family.Tetra.Remedy
open Finset
open scoped Classical
variable {n : ℕ} {g : ℕ}

theorem balance (I : Support (Fin n)) (X : Configuration (Fin n) 2)
    (x y z : Fin n → ℕ) (sum3 : ∀ i, I i → x i + y i + z i = 3)
    (hx : ∀ i, X i 0 = x i) (hy : ∀ i, X i 1 = y i)
    (good : Good g) (occ : ∀ j : Fin 10, g.testBit j →
      ∃ i : Subtype I, X i.val 0 - 1 = dx j ∧ X i.val 1 - 1 = dy j) :
    ∃ w : Comparison (Fin n), w.imageSupport = I ∧ ∀ j, w.agrees (fun i => X i j) := by
  obtain ⟨r,hp,hq,ne,supp,mass,hs,ha,hb,hc⟩ := exists_of_good good
  have all (j : Fin 10) : ∃ i : Subtype I,
      g.testBit j → X i.val 0 - 1 = dx j ∧ X i.val 1 - 1 = dy j := by
    by_cases e : g.testBit j
    · obtain ⟨i,hi⟩ := occ j e
      exact ⟨i,fun _ => hi⟩
    · obtain ⟨i,_⟩ := occ r.p hp
      exact ⟨i,fun h => (e h).elim⟩
  choose R hR using all
  let N (i : Subtype I) (j) := x i.val * r.a j + y i.val * r.b j + z i.val * r.c j
  let Ω := Σ i : Subtype I, Fin 3 ⊕ (Σ j : Fin 10, Fin (N i j))
  let L (t : Ω) := Sum.elim (fun _ => t.1.val) (fun u => (R u.1).val) t.2
  have onto (i : Subtype I) : ∃ t, L t = i.val := ⟨⟨i,.inl 0⟩,rfl⟩
  have mix : ∃ a b, L a ≠ L b := by
    obtain ⟨a,ea⟩ := onto (R r.p)
    obtain ⟨b,eb⟩ := onto (R r.q)
    refine ⟨a,b,?_⟩
    rw [ea,eb]
    intro eq
    have pe := hR r.p hp
    rw [eq] at pe
    have qe := hR r.q hq
    exact ne.elim (fun f => f (pe.1.symm.trans qe.1)) (fun f => f (pe.2.symm.trans qe.2))
  let D (k : Fin 2) (j) := ![dx,dy] k j
  have eval (k : Fin 2) (j : Fin 10) (hj : g.testBit j) :
      X (R j).val k - 1 = D k j := by
    fin_cases k
    · exact (hR j hj).1
    · exact (hR j hj).2
  have scalar (i : Subtype I) (k : Fin 2) :
      3 * (X i.val k - 1) +
        ((x i.val : ℤ) * (∑ j, (r.a j : ℤ) * D k j) +
         (y i.val : ℤ) * (∑ j, (r.b j : ℤ) * D k j) +
         (z i.val : ℤ) * (∑ j, (r.c j : ℤ) * D k j)) = 0 := by
    have := sum3 i.val i.property
    fin_cases k
    · simp only [D,Fin.zero_eta,Matrix.cons_val_zero,ha.1,hb.1,hc.1,hx]
      omega
    · simp only [D,show (⟨1,by decide⟩ : Fin 2) = 1 from rfl,Matrix.cons_val_one,Matrix.cons_val_zero,ha.2,hb.2,hc.2,hy]
      omega
  have bal (k) : ∑ t, (X (L t) k - 1) = 0 := by
    unfold Ω
    rw [Fintype.sum_sigma]
    refine sum_eq_zero (fun i _ => ?_)
    have repl (j) : (N i j : ℤ) * (X (R j).val k - 1) = (N i j : ℤ) * D k j := by
      cases e : g.testBit j with
      | true => rw [eval k j e]
      | false =>
        obtain ⟨_,e1,e2,e3⟩ := supp j e
        simp [N,e1,e2,e3]
    rw [Fintype.sum_sum_type]
    simp only [L,Sum.elim_inl,Sum.elim_inr,Fintype.sum_sigma,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,repl]
    simp only [N,Nat.cast_add,Nat.cast_mul,add_mul,mul_assoc,sum_add_distrib,←mul_sum]
    exact scalar i k
  have right (k) : ∑ j, r.s j * X (R j).val k = 1 := by
    have repl (j) : r.s j * (X (R j).val k - 1) = r.s j * D k j := by
      cases e : g.testBit j with
      | true => rw [eval k j e]
      | false => rw [(supp j e).1,zero_mul,zero_mul]
    have h : ∑ j, r.s j * (X (R j).val k - 1) = 0 := by
      simp only [repl]
      fin_cases k
      · exact hs.1
      · exact hs.2
    simpa only [mul_sub,mul_one,sum_sub_distrib,mass,sub_eq_zero] using h
  obtain ⟨w,hw,im⟩ := balanced_comparison (X:=X) (q:=fun _ => 1)
    L mix bal (fun j => (R j).val) (fun j => onto (R j)) r.s mass right
  refine ⟨w,?_,hw.1⟩
  funext i
  apply propext
  rw [im]
  constructor
  · rintro ⟨⟨t,a|⟨j,u⟩⟩,rfl⟩
    · exact t.property
    · exact (R j).property
  · intro hi
    exact onto ⟨i,hi⟩

assert_kernel_only balance
end Zakharov.Family.Tetra.Remedy
