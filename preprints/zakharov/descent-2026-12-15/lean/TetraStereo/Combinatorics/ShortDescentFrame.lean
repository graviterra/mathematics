import TetraStereo.Combinatorics.ShortDescentLine
import TetraStereo.Combinatorics.ShortTransportDecision

/-!
# Four arbitrary global readings modulo constants suffice

Represent each prime-field value by an integer only to call the
affine completion lemma. No height bound is needed. The replacement
retains the four prescribed rows exactly, in their original order.
-/
namespace Zakharov.Transport
open EmptySimplexPacking ShortDimension

variable {ι K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem Readout.enlarge {X Y : ι → Fin 5 → K} (h : Readout p X)
    (le : LinearMap.range (ev X) ≤ LinearMap.range (ev Y)) : Readout p Y := by
  intro f mix
  obtain ⟨r,⟨c,u,hr⟩,hn⟩ := h f mix
  obtain ⟨⟨a,v⟩,e⟩ := le (show ev X (c,u) ∈ LinearMap.range (ev X) from ⟨_,rfl⟩)
  exact ⟨r,⟨a,v,fun i => (hr i).trans (congrFun e.symm (f i))⟩,hn⟩

variable [Fintype ι]

def PrimeRows (X : ι → Fin 5 → K) {k : ℕ} (A : Matrix (Fin (k+1)) ι (ZMod p)) : Prop :=
  (∀ i, A 0 i = 1) ∧ LinearIndependent (ZMod p) A.row ∧
  ∀ j, ∃ c : K, ∃ u : Fin 5 → K, ∀ i,
    algebraMap (ZMod p) K (A j i) = c + ∑ l, u l * X i l

theorem PrimeRows.independent {X : ι → Fin 5 → K} {k : ℕ}
    {A : Matrix (Fin (k+1)) ι (ZMod p)} (ha : PrimeRows X A) :
    LinearIndependent K (A.map (algebraMap (ZMod p) K)).row := by
  obtain ⟨c,_,hc⟩ := ShortMinors.exists_minor _ ha.2.1
  apply ShortMinors.independent_of_minor _ c
  let φ := algebraMap (ZMod p) K
  exact (φ.map_det (A.submatrix id c)) ▸ (map_ne_zero_iff φ φ.injective).mpr hc

theorem frame_descent (hp : 2 ^ Fintype.card ι < p)
    {X : ι → Fin 5 → K} (h : Readout p X)
    {A : Matrix (Fin (4+1)) ι (ZMod p)} (ha : PrimeRows X A) :
    ∃ y : ι → ZMod p, Hollow p (fun i =>
      Fin.cons (α:=fun _ : Fin 5 => ZMod p) (y i) (fun j => A j.succ i)) := by
  let M := A.map (fun a => (a.val : ℤ))
  have one (i) : M 0 i = 1 := by
    simp only [M,Matrix.map_apply,ha.1,ZMod.val_one, Nat.cast_one]
  have e (j i) : (M j i : K) = algebraMap (ZMod p) K (A j i) := by
    have e := congrArg (algebraMap (ZMod p) K) (ZMod.natCast_zmod_val (A j i))
    simpa only [M,Matrix.map_apply,Int.cast_natCast,map_natCast] using e
  have hi : LinearIndependent K (M.map (Int.castRingHom K)).row := by
    have hm : M.map (Int.castRingHom K) = A.map (algebraMap (ZMod p) K) := by
      ext j i
      exact e j i
    rw [hm]
    exact ha.independent
  obtain ⟨x,hx⟩ := Last.frame M X one hi (fun j => by
    obtain ⟨c,u,hu⟩ := ha.2.2 j
    exact ⟨c,u,fun i => (e j i).trans (hu i)⟩)
  have hr := h.enlarge hx
  unfold Last.point Last.coords at hr
  simp only [e] at hr
  obtain ⟨φ,H⟩ := line_descent hp (fun i j => A j.succ i) x hr
  exact ⟨φ ∘ x,H⟩

theorem global_of_frame (hp : 2 ^ Fintype.card ι < p)
    {X : ι → Fin 5 → K} (h : Readout p X)
    {A : Matrix (Fin (4+1)) ι (ZMod p)} (ha : PrimeRows X A) :
    ∃ Y : ι → Fin 5 → K, Global p Y := by
  obtain ⟨_,hy⟩ := frame_descent hp h ha
  exact ⟨_,global_of_hollow K hy⟩

assert_kernel_only Readout.enlarge
assert_kernel_only PrimeRows.independent
assert_kernel_only frame_descent
assert_kernel_only global_of_frame
#print axioms Zakharov.Transport.frame_descent
end Zakharov.Transport
