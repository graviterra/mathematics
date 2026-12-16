import TetraStereo.Combinatorics.ShortTransportPeriod
import TetraStereo.Combinatorics.ShortTransportFinite

/-!
# One explicit finite field in place of the algebraic closure

This equivalence holds even at small primes. In equal characteristic
no small-integer condition on the prime is needed.
-/
namespace Zakharov.Transport
open Short
variable {p m r : ℕ} [Fact p.Prime]
local notation "F" => AlgebraicClosure (ZMod p)

def period (r : ℕ) : ℕ := (factor (2^(depth r)))^r

theorem period_pos (r : ℕ) : 0 < period r := Nat.pow_pos (factor_pos _)

noncomputable def extension (p r : ℕ) [Fact p.Prime] :
    Subfield (AlgebraicClosure (ZMod p)) :=
  (iterateFrobenius _ p (period r)).eqLocusField (RingHom.id _)

theorem field_size (p r : ℕ) [Fact p.Prime] :
    Nat.card (extension p r) = p^(period r) :=
  fixed_size p _ (period_pos r)

instance (p r : ℕ) [Fact p.Prime] : Finite (extension p r) :=
  Nat.finite_of_card_ne_zero
    (by rw [field_size]; exact (Nat.pow_pos (Fact.out : p.Prime).pos).ne')

theorem restricted.descend (h : restricted F m r) : restricted (extension p r) m r := by
  obtain ⟨T,X,u,hx,hu⟩ := h
  obtain ⟨K,f,g,c,Y,tr,v,hv⟩ := finite_entries X u hu
  have ok : (sameIntegers K F).Sound (depth r) := by
    rintro _ _ ⟨z,_,rfl,rfl⟩
    exact (CharP.intCast_eq_zero_iff K p z).trans (CharP.intCast_eq_zero_iff F p z).symm
  obtain ⟨S,os,fs,sub,w,hw⟩ := extend_fixed _ ok start_fixed Nat.zero_lt_one le_rfl v
  rw [one_mul] at fs
  obtain ⟨Z,tz,hz⟩ := move_entries S (X := Y) hv hw
    (fun z h => sub _ _ ⟨z,by simpa only [height,pow_zero,mul_one] using h,rfl,rfl⟩) os
  let a : Fin r → extension p r := fun j => ⟨w j,fs (hw j)⟩
  have mem (i j) : Z i j ∈ extension p r := by
    rcases hz i j with ⟨z,_,e⟩|⟨l,e⟩
    · rw [e]
      exact (extension p r).intCast_mem z
    · exact e.symm ▸ (a l).property
  let W : Fin m → Fin 5 → extension p r := fun i j => ⟨Z i j,mem i j⟩
  have tw : Last.RowsTransfer Z W := by
    intro H _ g t _ ht
    exact affine_descent (Z ∘ g) (W ∘ g) (fun _ _ => rfl) t ht
  refine ⟨T,W,a,tw.fit T le_rfl id (tz.fit T le_rfl id (tr.fit T le_rfl id hx)),?_⟩
  intro i j
  rcases hz i j with ⟨z,h,e⟩|⟨l,e⟩
  · exact .inl ⟨z,h,Subtype.ext (by simpa [W] using e)⟩
  · exact .inr ⟨l,Subtype.ext e⟩

theorem restricted.ascend (h : restricted (extension p r) m r) : restricted F m r := by
  obtain ⟨T,X,u,hx,hu⟩ := h
  let f := (extension p r).subtype
  let Y := fun i j => f (X i j)
  have tr : Last.RowsTransfer X Y := by
    intro H _ g t _ ht
    obtain ⟨c,b,hb⟩ := ht
    refine ⟨f c,fun j => f (b j),fun i => ?_⟩
    simpa [Y] using congrArg f (hb i)
  refine ⟨T,Y,f ∘ u,tr.fit T le_rfl id hx,?_⟩
  intro i j
  rcases hu i j with ⟨z,h,e⟩|⟨l,e⟩
  · exact .inl ⟨z,h,by simp [Y,e]⟩
  · exact .inr ⟨l,congrArg f e⟩

theorem finite_iff : restricted (extension p r) m r ↔ restricted F m r :=
  ⟨restricted.ascend,restricted.descend⟩

assert_kernel_only field_size
assert_kernel_only restricted.descend
assert_kernel_only restricted.ascend
assert_kernel_only finite_iff
#print axioms Zakharov.Transport.finite_iff
end Zakharov.Transport
