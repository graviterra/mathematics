import TetraStereo.Combinatorics.ShortTransportLocal
import TetraStereo.Combinatorics.ShortTransportExample

/-!
# Two finite extremal problems differing only in where the reading is prime-valued

Both predicates allow a different affine form for each mixed list.
The global version requires its values to lie in the prime field at
every label. Equality of the maximum sizes permits a change of points.
-/
namespace Zakharov.Transport
open Short EmptySimplexPacking Finset
variable {ι K : Type} [Field K] {p m r : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem Global.local_reading {X : ι → Fin 5 → K} (h : Global p X) : Readout p X := by
  intro f mixed
  obtain ⟨r,⟨c,u,e⟩,ne⟩ := h f mixed
  exact ⟨r ∘ f,⟨c,u,fun i => e (f i)⟩,ne⟩

theorem global_of_hollow (K : Type) [Field K] [Algebra (ZMod p) K]
    {Y : ι → Fin 5 → ZMod p} (h : Hollow p Y) :
    Global p (fun i j => algebraMap (ZMod p) K (Y i j)) := by
  rintro f ⟨s,t,ne⟩
  have nz : ∑ i, Y (f i) ≠ 0 := fun he => ne (h f he s t)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp nz
  refine ⟨fun i => Y i j,⟨0,fun l => if l = j then 1 else 0,fun i => ?_⟩,
    by simpa [sum_apply] using hj⟩
  simp

theorem global_max (K : Type) [Field K] [Algebra (ZMod p) K] :
    (∃ X : Fin m → Fin 5 → K, Global p X) ↔ m ≤ weak p 5 := by
  rw [← wSizes_iff (Fact.out : p.Prime)]
  exact ⟨fun ⟨X,h⟩ => of_global X h,fun ⟨_,h⟩ => ⟨_,global_of_hollow K h⟩⟩

def GlobalTest (p m r : ℕ) [Fact p.Prime] : Prop :=
  ∃ X : Fin m → Fin 5 → extension p r, Global p X ∧
    ∃ u : Fin r → extension p r, Entries X u

theorem Normal.global_iff (a : Normal m r) (hp : 2^1048576 < p) :
    GlobalTest p m r ↔ m ≤ weak p 5 := by
  refine ⟨fun ⟨X,h,_⟩ => (global_max _).mp ⟨X,h⟩,fun hw => ?_⟩
  obtain ⟨T,X,u,ht,hu⟩ := a p hp hw
  have hx := readout_iff_hollow.mp (readout_of_tree hp T ht)
  let f := algebraMap (ZMod p) (extension p r)
  refine ⟨_,global_of_hollow _ hx,f ∘ u,?_⟩
  intro i j
  rcases hu i j with ⟨z,h,e⟩|⟨l,e⟩
  · exact .inl ⟨z,h,(congrArg f e).trans (map_intCast f z)⟩
  · exact .inr ⟨l,congrArg f e⟩

theorem comparison (hp : threshold 106 < p) (lo : 43 ≤ m) (hi : m ≤ 53) :
    (LocalTest p m 106 ↔ m ≤ L 5) ∧ (GlobalTest p m 106 ↔ m ≤ weak p 5) := by
  have a : Normal m 106 := budget lo (by omega) (by omega) (by omega)
  exact ⟨a.local_iff hp (by omega) (by omega),a.global_iff (parts hp).1⟩

theorem exchange (hp : threshold 106 < p) :
    weak p 5 = L 5 ↔ ∀ m, 43 ≤ m → m ≤ 53 → LocalTest p m 106 → GlobalTest p m 106 := by
  constructor
  · intro eq m lo hi h
    obtain ⟨loc,glob⟩ := comparison hp lo hi
    exact glob.mpr ((loc.mp h).trans eq.ge)
  · intro h
    have le := upper_106 Fact.out hp
    by_contra ne
    obtain ⟨hi,ht⟩ := (local_shortfall hp).mp (lt_of_le_of_ne le ne)
    have lo : 42 ≤ weak p 5 := (le_max_left _ _).trans (Last.five_lower (parts hp).1)
    have lb : 43 ≤ weak p 5 + 1 := Nat.succ_le_succ lo
    exact (Nat.not_succ_le_self _) ((comparison hp lb hi).2.mp (h _ lb hi ht))

theorem unrestricted_comparison (hp : threshold 630 < p) (lo : 2 ≤ m) (hi : m ≤ 126) :
    ((∃ X : Fin m → Fin 5 → extension p 630, Readout p X) ↔ m ≤ L 5) ∧
    ((∃ X : Fin m → Fin 5 → extension p 630, Global p X) ↔ m ≤ weak p 5) :=
  ⟨local_max hp lo hi,global_max _⟩

assert_kernel_only Global.local_reading
assert_kernel_only global_of_hollow
assert_kernel_only global_max
assert_kernel_only Normal.global_iff
assert_kernel_only comparison
assert_kernel_only exchange
assert_kernel_only unrestricted_comparison
#print axioms Zakharov.Transport.comparison
#print axioms Zakharov.Transport.exchange
#print axioms Zakharov.Transport.unrestricted_comparison
end Zakharov.Transport
