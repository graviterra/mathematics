import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefReachableRefresh

/-!
# Uniformity on compact sets of endpoint pairs

Every sufficiently large number of refreshed legs works simultaneously for
the chosen compact set. The velocities may depend on both endpoints and the
number of legs. No rate or uniform probability lower bound is claimed.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter Refocus
open scoped Topology

variable {Y : Type} {R : Y → Y → Prop} {a b c : Y} {m n : ℕ}

theorem Legs.trans (e : Legs R a m b) (f : Legs R b n c) :
    Legs R a (m+n) c := by
  induction f with
  | stay => exact e
  | step _ h ih => exact ih.step h

theorem Legs.pad (e : Legs R a n b) (hs : Symmetric R) (hb : ∃ c, R b c) (k : ℕ) :
    Legs R a (n+2*k) b := by
  obtain ⟨c,hc⟩ := hb
  induction k with
  | zero => exact e
  | succ k ih =>
    rw [show n+2*(k+1) = n+2*k+1+1 by omega]
    exact (ih.step hc).step (hs hc)

theorem Legs.all_large (hs : Symmetric R) (hc : ∀ a b, ∃ n, Legs R a (2*n) b)
    (a b : Y) (hb : ∃ c, R b c) :
    ∀ᶠ n in atTop, Legs R a n b := by
  obtain ⟨n,e⟩ := hc a b
  obtain ⟨c,hc'⟩ := hb
  obtain ⟨m,f⟩ := hc a c
  filter_upwards [eventually_ge_atTop (2*n+2*m+1)] with j hj
  by_cases he : j % 2 = 0
  · rw [show j = 2*n+2*((j-2*n)/2) by omega]
    exact e.pad hs ⟨c,hc'⟩ _
  · rw [show j = 2*m+1+2*((j-(2*m+1))/2) by omega]
    exact (f.step (hs hc')).pad hs ⟨c,hc'⟩ _

theorem Legs.compact [TopologicalSpace Y] (hs : Symmetric R)
    (hl : ∀ x, ∃ k, Reaches R x k) (hg : ∀ x y, ∀ᶠ n in atTop, Legs R x n y)
    {K : Set (Y × Y)} (hk : IsCompact K) :
    ∀ᶠ n in atTop, ∀ z ∈ K, Legs R z.1 n z.2 := by
  have he : ∀ᶠ w : ℕ × (Y × Y) in atTop ×ˢ 𝓝ˢ K, Legs R w.2.1 w.1 w.2.2 := by
    apply hk.mem_prod_nhdsSet_of_forall
    rintro ⟨x,y⟩ _
    obtain ⟨_,m,_,hx⟩ := hl x
    obtain ⟨_,k,_,hy⟩ := hl y
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hg x y)
    rw [nhds_prod_eq]
    filter_upwards [(eventually_ge_atTop (2*m+N+2*k)).prod_mk (hx.prod_mk hy)] with w hw
    obtain ⟨hn,hx',hy'⟩ := hw
    let j := w.1 - 2*m - 2*k
    have hj : N ≤ j := by unfold j; omega
    have e := ((hx'.reverse.legs hs).trans (hN j hj)).trans (hy'.legs hs)
    rwa [show 2*m+j+2*k = w.1 by unfold j; omega] at e
  exact he.curry.mono fun _ h => h.self_of_nhdsSet

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F : X → X} {U : X → ℝ} {h : ℝ} {A T : X →L[ℝ] X}

theorem Refocus.Split.compact_refresh (r : Split F U A T) (ha : AnalyticOnNhd ℝ F univ)
    (hh : 0 < h) (hq : quiet A T {h} = ⊥) {K : Set (X × X)} (hk : IsCompact K) :
    ∀ᶠ n in atTop, ∀ z ∈ K, ∃ p : Fin n → X, refresh r.complete h z.1 n p = z.2 := by
  have hs : Symmetric (Arrival F h) := fun _ _ e => e.reverse
  have hb (x : X) : ∃ y, Arrival F h x y :=
    ⟨_,_,_,r.complete.run (x,0),by rw [r.complete.start],rfl⟩
  have he := Legs.compact hs (fun x => ⟨_,r.reaches_arrival ha hh hq x⟩)
    (fun x y => Legs.all_large hs (r.global_legs ha hh hq) x y (hb y)) hk
  exact he.mono fun _ e z hz => (e z hz).refresh_eq r.complete r.regular

assert_kernel_only Legs.trans
assert_kernel_only Legs.pad
assert_kernel_only Legs.all_large
assert_kernel_only Legs.compact
assert_kernel_only Refocus.Split.compact_refresh

end TetraStereo.Engine.RingSaddle.Passage
end
