import TetraStereo.Combinatorics.LatticeFlat

/-! # The support of a cubic evaluation in four dimensions spans

If a cubic representation of a new point were confined to a hyperplane,
project to three coordinates. The induced quadratic relations put all
remaining labels on a line. A final linear test on that line contradicts
unit mass even when there are only one or two remaining labels.
-/
namespace Zakharov.Ratio
open Finset EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {ι : Type} [Fintype ι] {p d : ℕ} [Fact p.Prime]

def Eval (v : ι → Space p 4) (q : Space p 4) (w : ι → ZMod p) : Prop :=
  ∀ l : List (Fin 4), l.length ≤ 3 → ∑ i, w i * mon l (v i) = mon l q

theorem unique_zero {v : ι → Space p d} (hv : Hollow p v) {w : ι → ZMod p}
    (hw : Kills v w d) {a : ι} (ha : w a = 0) (i : ι) : w i = 0 := by
  have h := low_iterate hw (p-1)
  have e := (low_const h (by ring_nf; omega) (v i) (v a)).1
  rw [diag hv,diag hv,ha,zero_pow (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt).ne'] at e
  exact eq_zero_of_pow_eq_zero e

theorem no_projection {v : ι → Space p 4} (hv : Hollow p v)
    {q : Space p 4} (fresh : ∀ i, v i ≠ q)
    (r : Fin 3 → Fin 4) (hr : Hollow p (fun i j => v i (r j)))
    {w : ι → ZMod p} (he : Eval v q w) : False := by
  have mass : ∑ i, w i = 1 := by simpa [mon] using he [] (by simp)
  obtain ⟨a,nz⟩ : ∃ a, w a ≠ 0 := by
    by_contra! none
    simp [none] at mass
  have hk (j) : Kills (fun i l => v i (r l)) (fun i => w i * (v i j - q j)) 3 := by
    intro L hl
    have a1 := he (j :: L.map r) (by simp; omega)
    have a2 := he (L.map r) (by simp; omega)
    simp only [mon,List.map_cons,List.prod_cons,List.map_map,Function.comp_def] at a1 a2
    simp only [mon,mul_sub,sub_mul,mul_assoc,sum_sub_distrib,mul_left_comm _ (q j),←mul_sum]
    rw [a1,a2,sub_self]
  obtain ⟨k,ne⟩ := Function.ne_iff.mp (fresh a)
  let u (j : Fin 4) (i : ι) := w i * (v i j - q j)
  have pivot : u k a ≠ 0 := mul_ne_zero nz (sub_ne_zero.mpr ne)
  have nonzero (i : ι) : w i ≠ 0 := by
    intro h
    exact pivot (unique_zero hr (hk k) (a:=i) (by simp [h]) a)
  have line (i : ι) (j : Fin 4) :
      u k a * (v i j - q j) = u j a * (v i k - q k) := by
    have kill : Kills (fun i l => v i (r l))
        (fun x => u k a * u j x - u j a * u k x) 3 := by
      intro l hl
      simp only [sub_mul,mul_assoc,sum_sub_distrib,←mul_sum]
      simp only [u,hk j l hl,hk k l hl,mul_zero,sub_zero]
    have h := unique_zero hr kill (a:=a) (by simp [mul_comm]) i
    apply mul_left_cancel₀ (nonzero i)
    change u k a * (w i * _) - u j a * (w i * _) = 0 at h
    rw [mul_left_comm (w i), mul_left_comm (w i)]
    exact sub_eq_zero.mp h
  have hone : Hollow p (fun i (_ : Fin 1) => v i k) := by
    intro t ht
    apply hv t
    have hz : ∑ b, v (t b) k = 0 := by simpa [sum_apply] using congrFun ht 0
    funext j
    have e := sum_congr (s₁:=univ) (s₂:=univ) rfl (fun b _ => line (t b) j)
    simp only [←mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      ZMod.natCast_self,zero_mul,sub_zero,hz,mul_zero] at e
    simpa [sum_apply] using (mul_eq_zero.mp e).resolve_left pivot
  have kill : Kills (fun i (_ : Fin 1) => v i k) (fun i => u k i * (v i k - v a k)) 1 := by
    intro l hl
    have e : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    have h1 : ∑ i, w i * v i k = q k := by simpa [mon] using he [k] (by simp)
    have h2 : ∑ i, w i * (v i k * v i k) = q k * q k := by
      simpa [mon] using he [k,k] (by simp)
    have h0 : ∑ i, u k i = 0 := by simpa [u,mon] using hk k [] (by simp)
    simp only [mon,List.map_nil,List.prod_nil,mul_one,mul_sub,sum_sub_distrib,←sum_mul,h0,
      zero_mul,sub_zero]
    simp only [u,mul_sub,sub_mul,mul_assoc,mul_left_comm _ (q k),sum_sub_distrib,←mul_sum]
    rw [h2,h1,sub_self]
  have same (i : ι) : v i k = v a k :=
    sub_eq_zero.mp ((mul_eq_zero.mp (unique_zero hone kill (a:=a) (by simp) i)).resolve_left
      (fun h => pivot (unique_zero hr (hk k) h a)))
  have h : ∑ i, w i * v i k = q k := by simpa [mon] using he [k] (by simp)
  apply ne
  have eq : ∑ i, w i * v i k = ∑ i, w i * v a k := sum_congr rfl fun i _ => congrArg _ (same i)
  rwa [eq,←sum_mul,mass,one_mul] at h

assert_kernel_only no_projection
end Zakharov.Ratio
