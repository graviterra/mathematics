import TetraStereo.Combinatorics.GeoFlagData

/-! # Simultaneous lifting of two external facets and a split parent -/
namespace Zakharov.Family
open Filter Finset Specialize Specialize.Triple
open scoped Classical
variable {d n : ℕ}

private theorem parent_frame {p : ℕ} {z : Row (Fin n)} {Y : Fin n → ZMod p}
    {J : Support (Fin n)} {b : Fin d → Row (Fin n)}
    (h : ∃ a : Option (Fin d) → ZMod p, ∀ i, J i →
      (z i : ZMod p) = Y i + ∑ k, a k * layers b k i) :
    SameSpan J (fun k i => (extra (extra (extra (layers b) z) 0) 0 k i : ZMod p))
      (Sum.elim (fun k i => (layers b k i : ZMod p)) (![Y,0,0] : Fin 3 → Fin n → ZMod p)) := by
  obtain ⟨a,ha⟩ := h
  have mt : Mix (layers b) J Y 0 (fun i => (z i : ZMod p)) :=
    ⟨1,0,a,fun i hi => by simpa using ha i hi⟩
  have mu : Mix (layers b) J Y 0 (fun i => ((0 : ℤ) : ZMod p)) :=
    ⟨0,0,0,fun i _ => by simp⟩
  have mp : Mix (layers b) J (fun i => (z i : ZMod p)) (fun i => ((0 : ℤ) : ZMod p)) Y := by
    refine ⟨1,0,fun k => -a k,fun i hi => ?_⟩
    simp [ha i hi,neg_mul,sum_neg_distrib]
    abel
  have mq : Mix (layers b) J (fun i => (z i : ZMod p)) (fun i => ((0 : ℤ) : ZMod p)) 0 :=
    ⟨0,0,0,fun i _ => by simp⟩
  obtain ⟨s,e⟩ := change_plane (U := 0) (F := 0) (V := 0) mt mu mp mq
    ⟨0,0,fun i _ => by simp⟩
  simpa using e

theorem flagLift (f : Family (d+3) n) (b : Fin d → Row (Fin n)) (h : ∀ i, f.Global (b i))
    (hi : f.Free b) (S : Fin 4 → Support (Fin n)) (J : Support (Fin n)) (r : Row (Fin n))
    (T U : Fin 4 → Row (Fin n)) (hr : f.data J r) (nr : ¬ Span (layers b) J r)
    (sub : ∀ g : Fin 4, 2 ≤ g → ∀ i, S g i → J i)
    (child : ∀ g : Fin 4, 2 ≤ g → T g = r)
    (gain : ∀ g, f.data (S g) (T g) ∧ f.data (S g) (U g) ∧
      (g < 2 → ¬ Span (layers b) (S g) (T g)) ∧ ¬ Span (extra (layers b) (T g)) (S g) (U g))
    (cover : ∀ w : Comparison (Fin n), (∀ i, w.agrees (b i)) →
      (w.On J → w.agrees r) → ∃ g, w.On (S g))
    (sep : f.FlagSeparated b S J r T U) : n ≤ L (d+3) := by
  let V (j : ℕ) := if h : ∃ v, f.FlagData b S J r T U j v then Classical.choose h else 0
  have hv : ∀ᶠ j in (u : Filter ℕ), f.FlagData b S J r T U j (V j) := by
    refine (f.flag_data b h hi S J r T U hr nr sub child gain sep).mono fun j hj => ?_
    rw [show V j = Classical.choose hj from dif_pos hj]
    exact Classical.choose_spec hj
  have big (M : ℕ) : ∀ᶠ j in (u : Filter ℕ), M < f.p j :=
    ((eventually_gt_atTop M).filter_mono (Ultrafilter.of_le _)).mono
      fun j hj => lt_of_lt_of_le hj (f.grows j)
  let Γ := {z : Fin 4 × Support (Fin n) // ∀ i, z.2 i → S z.1 i}
  let G (z : Γ) := z.val.1
  let I (z : Γ) := z.val.2
  have via (z : Γ) (r : Row (Fin n)) (hr : f.data (I z) r) :
      ∀ᶠ j in (u : Filter ℕ), Via (extra (extra (layers b) (T (G z))) (U (G z))) (V j (G z)) (I z) r :=
    (hv.and ((f.affine (I z) r).mp hr)).mono fun _ hj =>
      hj.1.2 (G z) (I z) z.property r hj.2
  choose Q hQ hq using fun z : Γ =>
    Specialize.single (extra (extra (layers b) (T (G z))) (U (G z))) (I z) (f.data (I z))
      u f.p f.prime big (fun j => V j (G z)) (via z)
  let P : Directions (Fin n) (Option (Option (Option (Option (Fin d))))) (Option (Fin d))
      (Option Γ) := ⟨fun g => g.elim J I, fun _ => layers b,fun g =>
        g.elim (extra (extra (extra (layers b) r) 0) 0)
          (fun z => extra (extra (extra (layers b) (T (G z))) (U (G z))) (Q z))⟩
  apply f.recover_rows b P (fun _ _ => rfl)
  · intro w hw hR
    obtain ⟨g,hg⟩ := cover w hw (fun hJ => hR none hJ (some (some none)))
    let z : Γ := ⟨(g,w.imageSupport),by rintro _ ⟨i,rfl⟩; exact hg i⟩
    apply f.obstruction w
    intro t ht
    have onz : w.On (P.region (some z)) := fun i => ⟨i,rfl⟩
    exact (Comparison.span (hR (some z) onz) (hQ z t ht)).integral
  · refine (hv.and (eventually_all.mpr hq)).mono ?_
    intro j hj
    letI : Fact (f.p j).Prime := ⟨f.prime j⟩
    obtain ⟨Y,P',Q',hparent,hp,hq',hs,mt,mu,mp,mq⟩ := hj.1.1
    choose s e using fun z : Γ =>
      change_plane ((mt (G z)).down z.property) ((mu (G z)).down z.property)
        ((mp (G z)).down z.property) ((mq (G z)).down z.property) (hj.2 z)
    let W (g : Option Γ) := g.elim (![Y 2,0,0] : Fin 3 → Fin n → ZMod (f.p j))
      (fun z => ![P' (G z),Q' (G z),fun i => s z * V j (G z) i])
    refine ⟨Y,W,?_,?_⟩
    · intro z k
      cases z with
      | none =>
        fin_cases k
        · exact Allowed.axis Y 2
        · exact Allowed.zero Y
        · exact Allowed.zero Y
      | some z =>
        fin_cases k
        · exact hp (G z)
        · exact hq' (G z)
        · exact hs (G z) (s z)
    · intro z
      cases z with
      | none => exact parent_frame hparent
      | some z => exact e z

assert_kernel_only flagLift
end Zakharov.Family
