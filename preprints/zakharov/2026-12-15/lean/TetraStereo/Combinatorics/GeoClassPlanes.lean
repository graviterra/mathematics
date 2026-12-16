import TetraStereo.Combinatorics.GeoClassPlaneData

/-!
# Three patches with two bounded gains each suffice in codimension three

A comparison agreeing on the global base must land in one patch. Each
patch needs two bounded rows independent modulo that base. The theorem
synchronizes the possibly varying planes and lifts to a single integer
configuration while deriving all further gains on smaller supports.
-/

namespace Zakharov.Family
open Filter Finset Specialize Specialize.Triple
open scoped Classical

variable {d n : ℕ}

private theorem planeBaseRow (b : Fin d → Row (Fin n)) (I : Support (Fin n))
    (k : Option (Fin d)) : Generated (fun i j => b j i) I (layers b k) := by
  cases k with
  | none => exact ⟨1,1,by decide,0,fun i _ => by simp [layers,extra]⟩
  | some k =>
    exact ⟨1,0,by decide,fun j => if j = k then 1 else 0,fun i _ => by simp [layers,extra]⟩

theorem planeLift (f : Family (d+3) n) (b : Fin d → Row (Fin n))
    (h : ∀ i, f.data (fun _ => True) (b i))
    (hi : ∀ᶠ j in (u : Filter ℕ), ∀ c : ZMod (f.p j), ∀ a : Fin d → ZMod (f.p j),
      (∀ i, c + ∑ k, a k * (b k i : ZMod (f.p j)) = 0) → c = 0 ∧ ∀ k, a k = 0)
    (S : Fin 3 → Support (Fin n))
    (cover : ∀ w : Comparison (Fin n), (∀ j, w.agrees (b j)) → ∃ g, w.On (S g))
    (gain : ∀ g, ∃ T U, f.data (S g) T ∧ f.data (S g) U ∧
      ¬ Span (layers b) (S g) T ∧ ¬ Span (extra (layers b) T) (S g) U) :
    ∃ x : Fin 3 → Fin n → ℤ, UnitConfig (joinRows (fun i k => b k i) x) := by
  choose T U ht hu nt nu using gain
  let V (j : ℕ) := if h : ∃ v, f.PlaneData b S T U j v then Classical.choose h else 0
  have hv : ∀ᶠ j in (u : Filter ℕ), f.PlaneData b S T U j (V j) := by
    refine (f.plane_data b h hi S T U ht hu nt nu).mono fun j hj => ?_
    rw [show V j = Classical.choose hj from dif_pos hj]
    exact Classical.choose_spec hj
  have big (M : ℕ) : ∀ᶠ j in (u : Filter ℕ), M < f.p j :=
    ((eventually_gt_atTop M).filter_mono (Ultrafilter.of_le _)).mono
      fun j hj => lt_of_lt_of_le hj (f.grows j)
  let Γ := {z : Fin 3 × Support (Fin n) // ∀ i, z.2 i → S z.1 i}
  let G (z : Γ) := z.val.1
  let I (z : Γ) := z.val.2
  have via (z : Γ) (r : Row (Fin n)) (hr : f.data (I z) r) :
      ∀ᶠ j in (u : Filter ℕ), Via (extra (extra (layers b) (T (G z))) (U (G z))) (V j (G z)) (I z) r :=
    (hv.and ((f.affine (I z) r).mp hr)).mono fun _ hj =>
      hj.1.2 (G z) (I z) z.property r hj.2
  choose Q hQ hq using fun z : Γ =>
    Specialize.single (extra (extra (layers b) (T (G z))) (U (G z))) (I z) (f.data (I z))
      u f.p f.prime big (fun j => V j (G z)) (via z)
  let P : Directions (Fin n) (Option (Option (Option (Option (Fin d))))) (Option (Fin d)) Γ :=
    ⟨I,fun _ => layers b,fun z => extra (extra (extra (layers b) (T (G z))) (U (G z))) (Q z)⟩
  apply f.threeLines (fun i k => b k i) P (Fin 3) (fun z => planeBaseRow b (I z))
  · intro w hw
    obtain ⟨g,hg⟩ := cover w hw
    let z : Γ := ⟨(g,w.imageSupport),by rintro _ ⟨i,rfl⟩; exact hg i⟩
    exact ⟨z,fun i => ⟨i,rfl⟩,hQ z⟩
  · refine (hv.and (eventually_all.mpr hq)).mono ?_
    intro j hj
    letI : Fact (f.p j).Prime := ⟨f.prime j⟩
    obtain ⟨Y,c,P',Q',hp,hq',hs,mt,mu,mp,mq⟩ := hj.1.1
    choose s e using fun z : Γ =>
      change_plane ((mt (G z)).down z.property) ((mu (G z)).down z.property)
        ((mp (G z)).down z.property) ((mq (G z)).down z.property) (hj.2 z)
    refine ⟨Y,c,fun z => ![P' (G z),Q' (G z),fun i => s z * V j (G z) i],?_,e⟩
    intro z k
    fin_cases k
    · exact hp (G z) (I z)
    · exact hq' (G z) (I z)
    · exact hs (G z) (I z) (s z)

theorem threePlanes (f : Family (d+3) n) (b : Fin d → Row (Fin n))
    (h : ∀ i, f.data (fun _ => True) (b i))
    (hi : ∀ᶠ j in (u : Filter ℕ), ∀ c : ZMod (f.p j), ∀ a : Fin d → ZMod (f.p j),
      (∀ i, c + ∑ k, a k * (b k i : ZMod (f.p j)) = 0) → c = 0 ∧ ∀ k, a k = 0)
    (S : Fin 3 → Support (Fin n))
    (cover : ∀ w : Comparison (Fin n), (∀ j, w.agrees (b j)) → ∃ g, w.On (S g))
    (gain : ∀ g, ∃ T U, f.data (S g) T ∧ f.data (S g) U ∧
      ¬ Span (layers b) (S g) T ∧ ¬ Span (extra (layers b) T) (S g) U) :
    n ≤ L (d+3) := by
  obtain ⟨x,hx⟩ := f.planeLift b h hi S cover gain
  exact le_csSup (lBounded _) (show n ∈ lSizes (d+3) from ⟨_,hx⟩)

assert_kernel_only planeLift
assert_kernel_only threePlanes
end Zakharov.Family
