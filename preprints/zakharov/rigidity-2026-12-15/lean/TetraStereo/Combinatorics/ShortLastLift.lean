import TetraStereo.Combinatorics.ShortLastParity
import TetraStereo.Combinatorics.SmallSpatialRank

/-! # A simultaneous lift of the tetrahedral chart at the only possible gap of six

Preserve the actual chart, together with two transverse field coordinates.
The population inequalities alone forget the common transverse plane.
-/
namespace Zakharov.Last
open Family EmptySimplexPacking Finset Ten Slice.Spatial.Grid
open scoped Classical

variable {p n : ℕ}

structure ChartLift (p n : ℕ) where
  b : Fin 3 → Row (Fin n)
  Y : Configuration (Fin n) 3
  Z : Fin n → Fin 2 → ZMod p
  flats : Flats b
  pull : ∀ j, Generated Y (fun _ => True) (b j)
  mem : ∀ i, Y i ∈ model7
  hollow : Hollow p (fun i => Fin.append (Z i) (fun j => (Y i j : ZMod p)))

private theorem radius : model7.all (fun y => decide (∀ j, (y j).natAbs ≤ 4)) = true :=
  by decide +kernel

theorem chart_lift [Fact p.Prime] (hp : 2^1048576 < p)
    {X : Fin n → Fin 5 → ZMod p} (hX : Hollow p X)
    {A : Matrix (Fin (3+1)) (Fin n) ℤ} (h : Root X A)
    {b : Fin 3 → Row (Fin n)} (hg : Flats b)
    (gen : ∀ j : Fin 3, ∃ c : ℤ, ∃ a : Fin 3 → ℤ, ∀ i, A j.succ i = c + ∑ l, a l * b l i)
    (hf : Fits (fun i l => b l i) model7) : Nonempty (ChartLift p n) := by
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨Y,mem,pull⟩ := hf
  have hr (i) : ∀ j, (Y i j).natAbs ≤ 4 :=
    of_decide_eq_true (List.all_eq_true.mp radius _ (mem i))
  have hi := chart_independent hp h.1 gen pull hr
  obtain ⟨Z,hz⟩ := many_fields (d:=3) (e:=2) X (fun j i => (Y i j : ZMod p))
    (chart_affine hp h gen pull) (fun c u e => by
      have zero := Fintype.linearIndependent_iff.mp hi (Fin.cons c u) (by
        funext i
        simpa [Fin.sum_univ_succ,sum_apply,Matrix.row,chartRows] using e i)
      exact ⟨zero 0,fun l => zero l.succ⟩)
  refine ⟨b,Y,fun i l => Z l i,hg,pull,mem,?_⟩
  intro a ha s t
  apply hX a _ s t
  have hZ (l : Fin 2) : ∑ q, Z l (a q) = 0 := by
    simpa [sum_apply] using congrFun ha (Fin.castAdd 3 l)
  have hY (l : Fin 3) : ∑ q, (Y (a q) l : ZMod p) = 0 := by
    simpa [sum_apply] using congrFun ha (Fin.natAdd 2 l)
  funext l
  obtain ⟨u,c,w,e⟩ := hz (fun i => X i l)
    ⟨0,fun j => if j = l then 1 else 0,fun i => by simp⟩
  simp only [sum_apply,Pi.zero_apply,e,sum_add_distrib]
  rw [sum_comm, sum_comm (s := univ) (t := univ)
    (f := fun q j => w j * (Y (a q) j : ZMod p))]
  simp [← mul_sum,hY,hZ,nsmul_eq_mul]

theorem chart_at_six [Fact p.Prime] (hp : 2^1048576 < p) (h4 : L 4 = 21)
    {X : Fin 48 → Fin 5 → ZMod p} (hX : Hollow p X)
    {A : Matrix (Fin (3+1)) (Fin 48) ℤ} (h : Root X A) : Nonempty (ChartLift p 48) := by
  obtain ⟨b,hb,ho,gen⟩ := saturation 0 h.1 h.2.1
  have hc := small_cost_prime hp (show 3 ≤ 6 by decide)
  have hg : Flats b := by
    intro r hr S v hv
    rw [← through_four Fact.out hp _ (show 2+r ≤ 4 by omega)]
    exact flat_prime (t:=3) (d:=2) hX h.1 hc h.2.2 gen S v hv
  have many : 8 < (univ.image (fun i l => b l i)).card := by
    have le := card_le_mul_card_image (f:=fun i l => b l i) univ 4 (fun z _ => by
      rw [← L_two]
      refine hg (r:=0) (by decide) _ (fun _ _ => 0) (fun j => ?_)
      exact ⟨1,z j,one_ne_zero,0,fun i hi => by
        simpa using congrFun (mem_filter.mp hi).2 j⟩)
    rw [card_univ,Fintype.card_fin] at le
    omega
  rcases solid b hb ho many with proj|cover
  · have := project_bound hb hg proj (by omega) (by decide)
    omega
  rcases spatial_window hg cover (by omega) (by decide) with ⟨_,he⟩|⟨fit,_⟩|⟨_,he⟩
  · omega
  · exact chart_lift hp hX h hg gen fit
  · omega

theorem six_chart [Fact p.Prime] (hp : 2^1048576 < p)
    (h : min (L 5) (weak p 5) + 6 ≤ max (L 5) (weak p 5)) :
    L 4 = 21 ∧ ∃ q > 2^1048576, q.Prime ∧ Nonempty (ChartLift q 48) := by
  obtain ⟨h4,cases⟩ := six hp h
  refine ⟨h4,?_⟩
  rcases cases with ⟨lo,hi⟩|⟨hi,lo⟩
  · obtain ⟨X,hX⟩ := (Short.wSizes_iff (Fact.out : p.Prime)).mpr hi.ge
    have narrow := up hp (by rw [lo]; decide) hX
    obtain ⟨t,ht,A,ha⟩ := narrow.2.1
    have ht' := ((narrow.2.2 t ht A ha).six (by omega) le_rfl).1
    subst t
    exact ⟨p,hp,Fact.out,chart_at_six hp h4 hX ha⟩
  · obtain ⟨X,hX⟩ := Short.lSizes_iff.mpr hi.ge
    have narrow := down hp (by rw [lo]; decide) hX
    obtain ⟨t,ht,A,ha⟩ := narrow.2.1
    have ht' := ((narrow.2.2 t ht A ha).six (by omega) le_rfl).1
    subst t
    obtain ⟨q,hq,pr,Y,hY,hY'⟩ := ha.specialize (2^1048576) hX
    exact ⟨q,hq,pr.out,chart_at_six hq h4 hY hY'⟩

assert_kernel_only chart_lift
assert_kernel_only chart_at_six
assert_kernel_only six_chart
end Zakharov.Last
