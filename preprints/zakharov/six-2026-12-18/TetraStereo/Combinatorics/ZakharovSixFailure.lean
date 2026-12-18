import TetraStereo.Combinatorics.ZakharovSixSpan
import TetraStereo.Combinatorics.ZakharovSixField
import TetraStereo.Combinatorics.ZakharovSixNoBinary
import TetraStereo.Combinatorics.ZakharovSixSegment
import TetraStereo.Combinatorics.ZakharovSixTransfer
import TetraStereo.Combinatorics.ZakharovSixUnsplit


/-!
# From arbitrarily large exceptional primes to a rational projection

The limit field is a quotient of a product of prime fields. Its precise
kernel permits transferring an affine partition back to the finite family.
A binary first reading would split the finite configurations into two
sets, each bounded in dimension five.
-/

namespace Zakharov.Six
open Filter EmptySimplexPacking

def Stable (d : ℕ) : Prop := ∃ M, ∀ p ≥ M, p.Prime → weak p d = L d

theorem exceptional_family {d : ℕ} (bad : ¬ Stable d) :
    ∃ (p : ℕ → ℕ) (X : ∀ j, Fin (L d + 1) → Fin d → ZMod (p j)),
      (∀ j, j ≤ p j) ∧ (∀ j, (p j).Prime) ∧ ∀ j, Hollow (p j) (X j) := by
  obtain ⟨B, hb⟩ := eventual_lower d
  unfold Stable at bad
  push_neg at bad
  have ex (j : ℕ) : ∃ p ≥ j, p.Prime ∧ L d + 1 ∈ wSizes p d := by
    obtain ⟨p, hp, prime, ne⟩ := bad (max B j)
    have le : L d + 1 ≤ weak p d :=
      Nat.succ_le_of_lt ((hb p ((le_max_left _ _).trans hp) prime).lt_of_ne ne.symm)
    obtain ⟨X, hX⟩ := weakAttained prime d
    let f := Fin.castLEEmb le
    exact ⟨p, (le_max_right _ _).trans hp, prime, X ∘ f,
      fun a hz i k => f.injective (hX (f ∘ a) hz i k)⟩
  choose p hg hp hx using ex
  change ∀ j, ∃ X : Fin (L d + 1) → Fin d → ZMod (p j), Hollow (p j) X at hx
  choose X hX using hx
  exact ⟨p, X, hg, hp, hX⟩

theorem Unsplit.segment {K : Type} [Field K] [CharZero K] {n k : ℕ}
    {X : Fin n → Fin 1 → ℚ} {Y : Fin n → Fin k → K}
    (us : Unsplit X Y) (hn : 2 ≤ n) : Active X Finset.univ := by
  by_contra hi
  obtain ⟨a, b, hb⟩ := binary_of_inactive hn X hi
  let f : (Fin 1 → ℚ) →ₗ[ℚ] K := (Algebra.linearMap ℚ K).comp (LinearMap.proj 0)
  have hf := (us f 0 (a : K) b (fun i => by simpa [f] using hb i)).1
  simpa [f] using LinearMap.congr_fun hf (fun _ => 1)

theorem failure_lift (five : Stable 5) (bad : ¬ Stable 6) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K)
      (X : Fin (L 6 + 1) → Fin 2 → ℚ) (Y : Fin (L 6 + 1) → Fin 4 → K),
      Admissible X Y ∧ Unsplit X Y := by
  obtain ⟨p, X, hg, hp, hx⟩ := exceptional_family bad
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨K, hK, h0, φ, surj, hφ⟩ := limit_field_exact p hp hg u hu
  let Z := fun _ : Fin (L 6 + 1) => (0 : Fin 0 → ℚ)
  let Y (i : Fin (L 6 + 1)) (k : Fin 6) := φ (fun j => X j i k)
  have adm : Admissible Z Y := transfer p hp X hx u φ (fun f => (hφ f).mpr)
  have ub := unsplit_limit p hp hg X hx u hu φ surj hφ five
  have us : Unsplit Z Y := Unsplit.initial ub
  have lo := Lower.ninety_six
  have hn : 2 ≤ L 6 + 1 := by omega
  obtain ⟨V,W,av,uv⟩ := promote_unsplit adm us
    (fun h => h.inactive adm (zero_active hn Z))
  obtain ⟨A,B,aa,ua⟩ := promote_unsplit av uv (fun h => h.inactive av (uv.segment hn))
  exact ⟨K, hK, h0, A, B, aa, ua⟩

end Zakharov.Six
