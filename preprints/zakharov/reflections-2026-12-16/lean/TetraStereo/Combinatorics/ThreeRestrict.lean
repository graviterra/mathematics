import TetraStereo.Combinatorics.ThreeDepend
import TetraStereo.Combinatorics.QuarticTriple

/-! # A collision on extra points cannot be confined to one projected hyperplane

Only the original labels need to be hollow after projection. The extra
points need to stay distinct from each other and from the original labels.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {F : Finset (Fin n)}
  {z : Fin 3 → Fin 5 → ℤ} [Fact p.Prime]

theorem three_restrict {v : Fin n → Space p 5}
    {r : Fin 4 → Fin 5} (hv : Hollow p (fun i : ↥F => fun j => v i.val (r j)))
    (inj : Function.Injective (Sum.elim (fun i : ↥F => fun j => v i.val (r j))
      (fun i j => point p (z i) (r j))))
    {w : Fin n ⊕ Fin 3 → ZMod p} (hw : Kills (marked v z) w 5)
    (off : ∀ i, i ∉ F → w (.inl i) = 0) (t : Fin 3) : w (.inr t) = 0 := by
  let q (i : Fin 3) (j) := point p (z i) (r j)
  let u (i : ↥F) (j) := v i.val (r j)
  let c := Sum.elim (fun i : ↥F => w (.inl i.val)) (fun i => w (.inr i))
  have kill : Kills (Sum.elim u q) c 5 := by
    intro l hl
    have h := hw (l.map r) (by simpa using hl)
    have eq := on_support F (fun i => w (.inl i) * mon (l.map r) (v i))
      (fun i hi => by simp [off i hi])
    simp only [Fintype.sum_sum_type,marked,c,Sum.elim_inl,Sum.elim_inr] at h ⊢
    rw [←eq] at h
    simpa only [mon,u,q,List.map_map,Function.comp_def] using h
  exact quartic_triple hv inj kill (.inr t)

theorem three_escape [NeZero n] (ho : HollowImage b) (hn : 124 ≤ n)
    (hp : 3 < p) (hv : Hollow p (cloud p b)) (hf : Peak b F)
    (keep : ∀ i, Carried b F (z i)) {r : Fin 4 → Fin 5}
    (proj : Hollow p (fun i : ↥F => fun j => cloud p b i.val (r j)))
    (inj : Function.Injective (Sum.elim (fun i : ↥F => fun j => cloud p b i.val (r j))
      (fun i j => point p (z i) (r j)))) : False := by
  obtain ⟨w,hw,i,ne⟩ := three_depend hv z hn
  apply ne
  apply three_restrict proj inj hw _ i
  exact fun j hj => three_113 hp ho hv (by omega) hf hf hf
    (fun l => by simpa using keep l) hw j (by simpa using hj)

assert_kernel_only three_restrict
assert_kernel_only three_escape
#print axioms Zakharov.Lattice.three_escape
end Zakharov.Lattice
