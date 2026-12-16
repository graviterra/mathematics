import TetraStereo.Combinatorics.PairSites

/-! # Four represented corners force a third carrier

A carrier through the joint support contains both adjacent supports.
If either neighbor is private, the joint point is private there too.
Thus both neighbors must also belong to the other carrier, forcing
at least three distinct shared points.
-/
namespace Zakharov.Lattice

open Finset Family
open scoped Classical

variable {n : ℕ} {b : Fin 5 → Row (Fin n)} {A B C : Finset (Fin n)}
  {q r s t : Fin 5 → ℤ}

theorem square_forces_three
    (one : ∀ F, Peak b F → ∀ {x y}, Site b F x → Site b F y → x = y)
    (two : ∀ F G, Peak b F → Peak b G → F ≠ G → ∀ {x y z},
      Shared b F G x → Shared b F G y → Shared b F G z → x = y ∨ x = z ∨ y = z)
    (ha : Represents b A q) (hb : Represents b B r) (hc : Represents b C s)
    (hd : Represents b (B ∪ C) t) (sz : 1 < A.card) (ab : A ⊆ B) (ac : A ⊆ C)
    (qr : q ≠ r) (qs : q ≠ s) (rt : r ≠ t) (st : s ≠ t) (diff : q ≠ t ∨ r ≠ s)
    (F G : Finset (Fin n)) (hf : Peak b F) (hg : Peak b G)
    (sub : ∀ U, Peak b U → A ⊆ U → U = F ∨ U = G) : False := by
  have ad : A ⊆ B ∪ C := ab.trans subset_union_left
  have argue (U V : Finset (Fin n)) (hu : Peak b U) (hv : Peak b V)
      (cov : ∀ T, Peak b T → A ⊆ T → T = U ∨ T = V) (du : B ∪ C ⊆ U) : False := by
    have other {S : Finset (Fin n)} {x : Fin 5 → ℤ}
        (rep : Represents b S x) (inc : A ⊆ S) (sd : S ⊆ B ∪ C) (ne : x ≠ t) :
        U ≠ V ∧ S ⊆ V := by
      by_contra bad
      have uniq (T) (ht : Peak b T) (sT : S ⊆ T) : T = U := by
        rcases cov T ht (inc.trans sT) with eq|eq
        · exact eq
        exact eq.trans (by_contra fun e => bad ⟨Ne.symm e,eq ▸ sT⟩)
      have hx : Site b U x := ⟨hu,S,rep,sz.trans_le (card_le_card inc),uniq⟩
      have ht : Site b U t := ⟨hu,B ∪ C,hd,sz.trans_le (card_le_card ad),
        fun T hT dt => uniq T hT (sd.trans dt)⟩
      exact ne (one U hu hx ht)
    obtain ⟨uv,bv⟩ := other hb ab subset_union_left rt
    have cv := (other hc ac subset_union_right st).2
    have dv := union_subset bv cv
    have share {S : Finset (Fin n)} {x : Fin 5 → ℤ}
        (rep : Represents b S x) (inc : A ⊆ S) (sd : S ⊆ B ∪ C) : Shared b U V x :=
      ⟨S,rep,sz.trans_le (card_le_card inc),sd.trans du,sd.trans dv,
        fun T hT sT => cov T hT (inc.trans sT)⟩
    have hq := share ha (Subset.refl _) ad
    have hr := share hb ab subset_union_left
    rcases diff with qt|rs
    · exact rt (((two U V hu hv uv hq hr (share hd ad (Subset.refl _))).resolve_left qr).resolve_left qt)
    · exact rs (((two U V hu hv uv hq hr (share hc ac subset_union_right)).resolve_left qr).resolve_left qs)
  obtain ⟨U,hU,du⟩ := Viable.extend (b:=b) (S:=B ∪ C) ⟨t,hd⟩
  rcases sub U (mem_peaks.mp hU) (ad.trans du) with rfl|rfl
  · exact argue _ _ hf hg sub du
  · exact argue _ _ hg hf (fun T ht at' => (sub T ht at').symm) du

assert_kernel_only square_forces_three
#print axioms Zakharov.Lattice.square_forces_three
end Zakharov.Lattice
