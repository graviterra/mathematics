import TetraStereo.Combinatorics.GeoClassPencils

/-!
# Three patches with one bounded gain each suffice in codimension two

A comparison agreeing on the global base must land in one patch. Each
patch needs just one row not already rationally affine on that base.
The theorem derives all extra rows on smaller supports, synchronizes the
three possibly varying directions, and lifts to an integer configuration.
-/

namespace Zakharov.Family
open Filter Finset Specialize
open scoped Classical

variable {d n : ℕ}

private theorem baseRow (b : Fin d → Row (Fin n)) (I : Support (Fin n))
    (k : Option (Fin d)) : Generated (fun i j => b j i) I (layers b k) := by
  cases k with
  | none => exact ⟨1,1,by decide,0,fun i _ => by simp [layers,extra]⟩
  | some k =>
    exact ⟨1,0,by decide,fun j => if j = k then 1 else 0,fun i _ => by simp [layers,extra]⟩

theorem threeLift (f : Family (d+2) n) (b : Fin d → Row (Fin n))
    (h : ∀ i, f.data (fun _ => True) (b i))
    (hi : ∀ᶠ j in (u : Filter ℕ), ∀ c : ZMod (f.p j), ∀ a : Fin d → ZMod (f.p j),
      (∀ i, c + ∑ k, a k * (b k i : ZMod (f.p j)) = 0) → c = 0 ∧ ∀ k, a k = 0)
    (S : Fin 3 → Support (Fin n))
    (cover : ∀ w : Comparison (Fin n), (∀ j, w.agrees (b j)) → ∃ g, w.On (S g))
    (gain : ∀ g, ∃ r, f.data (S g) r ∧ ¬ Generated (fun i k => b k i) (S g) r) :
    ∃ x : Fin 2 → Fin n → ℤ, UnitConfig (joinRows (fun i k => b k i) x) := by
  choose T ht ng using gain
  have miss (g : Fin 3) : ¬ Span (layers b) (S g) (T g) := by
    rintro ⟨c,hc,a,ha⟩
    refine ng g ⟨c,a none,hc,fun j => a (some j),fun i hi => ?_⟩
    simpa [Fintype.sum_option,layers,extra] using ha i hi
  let V (j : ℕ) := if h : ∃ v, f.Pencil b S T j v then Classical.choose h else 0
  have hv : ∀ᶠ j in (u : Filter ℕ), f.Pencil b S T j (V j) := by
    refine (f.pencils b h hi S T ht miss).mono fun j hj => ?_
    rw [show V j = Classical.choose hj from dif_pos hj]
    exact Classical.choose_spec hj
  have big (M : ℕ) : ∀ᶠ j in (u : Filter ℕ), M < f.p j :=
    ((eventually_gt_atTop M).filter_mono (Ultrafilter.of_le _)).mono
      fun j hj => lt_of_lt_of_le hj (f.grows j)
  let Γ := {z : Fin 3 × Support (Fin n) // ∀ i, z.2 i → S z.1 i}
  let G (z : Γ) := z.val.1
  let I (z : Γ) := z.val.2
  have via (z : Γ) (r : Row (Fin n)) (hr : f.data (I z) r) :
      ∀ᶠ j in (u : Filter ℕ), Via (extra (layers b) (T (G z))) (V j (G z)) (I z) r :=
    (hv.and ((f.affine (I z) r).mp hr)).mono fun _ hj =>
      hj.1.2 (G z) (I z) z.property r hj.2
  choose Q hQ hq using fun z : Γ =>
    Specialize.single (extra (layers b) (T (G z))) (I z) (f.data (I z))
      u f.p f.prime big (fun j => V j (G z)) (via z)
  let P : Directions (Fin n) (Option (Option (Option (Fin d)))) (Option (Fin d)) Γ :=
    ⟨I,fun _ => layers b,fun z => extra (extra (layers b) (T (G z))) (Q z)⟩
  apply f.threeLines (fun i k => b k i) P (Fin 2) (fun z => baseRow b (I z))
  · intro w hw
    obtain ⟨g,hg⟩ := cover w hw
    let z : Γ := ⟨(g,w.imageSupport),by rintro _ ⟨i,rfl⟩; exact hg i⟩
    exact ⟨z,fun i => ⟨i,rfl⟩,hQ z⟩
  · refine (hv.and (eventually_all.mpr hq)).mono ?_
    intro j hj
    letI : Fact (f.p j).Prime := ⟨f.prime j⟩
    obtain ⟨Y,c,H,a,hH,hs,_,ha⟩ := hj.1.1
    choose s e using fun z : Γ => triangle_of_via (T := T (G z)) (Y := H (G z)) (a (G z))
      (fun i hi => ha (G z) i (z.property i hi)) (hj.2 z)
    refine ⟨Y,c,fun z => ![H (G z),fun i => s z * V j (G z) i],?_,e⟩
    intro z k
    fin_cases k
    · exact hH (G z) (I z)
    · exact hs (G z) (I z) (s z)

theorem threePatches (f : Family (d+2) n) (b : Fin d → Row (Fin n))
    (h : ∀ i, f.data (fun _ => True) (b i))
    (hi : ∀ᶠ j in (u : Filter ℕ), ∀ c : ZMod (f.p j), ∀ a : Fin d → ZMod (f.p j),
      (∀ i, c + ∑ k, a k * (b k i : ZMod (f.p j)) = 0) → c = 0 ∧ ∀ k, a k = 0)
    (S : Fin 3 → Support (Fin n))
    (cover : ∀ w : Comparison (Fin n), (∀ j, w.agrees (b j)) → ∃ g, w.On (S g))
    (gain : ∀ g, ∃ r, f.data (S g) r ∧ ¬ Generated (fun i k => b k i) (S g) r) :
    n ≤ L (d+2) := by
  obtain ⟨x,hx⟩ := f.threeLift b h hi S cover gain
  exact le_csSup (lBounded _) (show n ∈ lSizes (d+2) from ⟨_,hx⟩)

assert_kernel_only threeLift
assert_kernel_only threePatches
end Zakharov.Family
