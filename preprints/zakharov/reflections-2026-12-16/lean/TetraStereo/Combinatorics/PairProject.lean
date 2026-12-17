import TetraStereo.Combinatorics.PairReduce

/-! # One flat and all additional sites remain distinct after projection -/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {F G A B : Finset (Fin n)}
  {q r s : Fin 5 → ℤ}

variable {κ : Type} [Fintype κ] {z : κ → Fin 5 → ℤ}

omit [Fintype κ] in
theorem pair_project [Fact p.Prime] {v : Fin n → Space p 5} (hv : Hollow p v)
    {a : ZMod p} {u : Space p 5} {k : Fin 5}
    (hk : u k ≠ 0) (van : ∀ i ∈ F, a + ∑ j, u j * v i j = 0)
    (zero : ∀ i, a + ∑ j, u j * point p (z i) j = 0)
    (inj : Function.Injective (fun i => point p (z i)))
    (fresh : ∀ i j, v i ≠ point p (z j)) (t : κ) :
    Hollow p (fun i : ↥F => fun j => v i.val (k.succAbove j)) ∧
      Function.Injective (Sum.elim (fun i : ↥F => fun j => v i.val (k.succAbove j))
        (fun i j => point p (z i) (k.succAbove j))) := by
  have hh : Hollow p (fun i : ↥F => v i.val) :=
    fun w hw i j => Subtype.ext (hv (fun l => (w l).val) hw i j)
  have drop (s) := drop_flat hh (fun i => fresh i.val s) hk
    (fun i => van i.val i.property) (zero s)
  have hi := hollow_injective (Fact.out : p.Prime).two_le (fun x : Space p 4 => by
    funext j; simp [nsmul_eq_mul]) (drop t).1
  refine ⟨(drop t).1,?_⟩
  rintro (i|l) (j|m) e
  · exact congrArg Sum.inl (hi e)
  · exact False.elim ((drop m).2 i e)
  · exact False.elim ((drop l).2 j e.symm)
  · apply congrArg Sum.inr
    by_contra ne
    have one : Hollow p (fun _ : Unit => point p (z l)) := fun _ _ _ _ => Subsingleton.elim _ _
    exact (drop_flat one (fun _ => inj.ne ne) hk (fun _ => zero l) (zero m)).2 () e

theorem pair_good (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i))
    (hf : Peak b F) (hq : ∀ i, Paired b F G (z i)) (hz : Function.Injective z) (t : κ) :
    ∃ N : ℕ, ∀ p > N, p.Prime → Hollow p (cloud p b) ∧
      ∃ (a : ZMod p) (u : Space p 5) (r : Fin 4 → Fin 5),
        (∀ i, a + ∑ j, u j * cloud p b i j = 0 ↔ i ∈ F) ∧
        (∀ i, a + ∑ j, u j * point p (z i) j = 0) ∧
        Hollow p (fun i : ↥F => fun j => cloud p b i.val (r j)) ∧
        Function.Injective (Sum.elim (fun i : ↥F => fun j => cloud p b i.val (r j))
          (fun i j => point p (z i) (r j))) := by
  let X := Sum.elim (fun i j => b j i) z
  obtain ⟨C,hC⟩ := retain_points X
  obtain ⟨M,hM⟩ := eventual_reduction hu
  obtain ⟨D,hD⟩ := pair_normal hf
  refine ⟨C + M + D,fun p hp pr => ?_⟩
  letI := Fact.mk pr
  have hv := hM p (by omega) pr
  have keep := hC p (by omega)
  have inj : Function.Injective (fun i => point p (z i)) :=
    fun i j e => hz (keep (.inr i) (.inr j) e)
  have fresh (i j) : cloud p b i ≠ point p (z j) := by
    obtain ⟨_,rep,large,_⟩ := hq j
    exact fun eq => marker_distinct hu rep large i (keep (.inl i) (.inr j) eq)
  obtain ⟨a,u,cut,van⟩ := hD p (by omega)
  have zero (i) : a + ∑ j, u j * point p (z i) j = 0 := by
    obtain ⟨_,rep,_,af,_⟩ := hq i
    exact van rep af
  obtain ⟨k,hk⟩ : ∃ k, u k ≠ 0 := by
    by_contra! bad
    have az : a = 0 := by simpa [bad] using zero t
    exact ho.proper hf.1 (eq_univ_of_forall (fun i => (cut i).mp (by simp [az,bad])))
  exact ⟨hv,a,u,k.succAbove,cut,zero,
    pair_project hv hk (fun i hi => (cut i).mpr hi) zero inj fresh t⟩

assert_kernel_only pair_project
assert_kernel_only pair_good
#print axioms Zakharov.Lattice.pair_good
end Zakharov.Lattice
