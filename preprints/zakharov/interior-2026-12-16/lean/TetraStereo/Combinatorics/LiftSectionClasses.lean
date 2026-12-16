import TetraStereo.Combinatorics.LiftSectionLine
import TetraStereo.Combinatorics.LiftSectionRational
import TetraStereo.Combinatorics.PairCut
import TetraStereo.Combinatorics.PairProject

/-! # Independence of one or two rational site classes

All marked points lie on F. They may be private there or shared with a
second specified support G meeting F. Multiplying by a normal to F
eliminates the other support. Projecting into four dimensions then proves
the marked coefficients vanish.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction Module
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {κ : Type}
  {z : κ → Fin 5 → ℤ} {F G : Finset (Fin n)}

noncomputable abbrev quarticClass (b : Fin 5 → Row (Fin n)) (q : Fin 5 → ℤ) :=
  (Submodule.span ℚ (Set.range (vertexColumn b))).mkQ (rationalColumn q)

variable [Fintype κ]

theorem restrict_two_marks [Fact p.Prime] {v : Fin n → Space p 5}
    {r : Fin 4 → Fin 5} (hv : Hollow p (fun i : ↥F => fun j => v i.val (r j)))
    (inj : Function.Injective (Sum.elim (fun i : ↥F => fun j => v i.val (r j))
      (fun i j => point p (z i) (r j))))
    {w : Fin n ⊕ κ → ZMod p} (hw : Kills (marked v z) w 5)
    (off : ∀ i, i ∉ F → w (.inl i) = 0)
    (size : Fintype.card κ ≤ 2) (t : κ) : w (.inr t) = 0 := by
  let q (i : κ) (j) := point p (z i) (r j)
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
  exact quartic_two_marks hv size inj kill t

theorem paired_classes (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i))
    (hn : 113 ≤ n) (hf : Peak b F) (hg : Peak b G) (meet : ∃ i, i ∈ F ∧ i ∈ G)
    (sites : ∀ j, Paired b F G (z j)) (inj : Function.Injective z)
    (size : Fintype.card κ ≤ 2) :
    LinearIndependent ℚ (fun j => quarticClass b (z j)) := by
  letI : NeZero n := ⟨by omega⟩
  apply Fintype.linearIndependent_iff.mpr
  intro w hw t
  let W := Submodule.span ℚ (Set.range (vertexColumn b))
  have mem : ∑ j, w j • rationalColumn (z j) ∈ W := by
    rw [← W.ker_mkQ,LinearMap.mem_ker,map_sum]
    simp only [map_smul]
    exact hw
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp mem
  let u := Sum.elim (fun i => -c i) w
  let X := Sum.elim (fun i j => b j i) z
  have eq : ∑ l, u l • rationalColumn (X l) = 0 := by
    simp only [Fintype.sum_sum_type,u,X,Sum.elim_inl,Sum.elim_inr,neg_smul,sum_neg_distrib]
    exact neg_add_eq_zero.mpr hc
  obtain ⟨N,hN⟩ := pair_good ho hu hf sites inj t
  obtain ⟨_,v,_,_,kill,keep⟩ := rationalColumn.specialize eq
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (N + (∑ j, (v j).natAbs) + 4)
  letI := Fact.mk pr
  obtain ⟨hv,a,y,r,cut,zero,proj,hi⟩ := hN p (by omega) pr
  have he : reduce p X = marked (cloud p b) z := by
    funext l
    cases l <;> rfl
  have kill' := kill p
  rw [he] at kill'
  exact (keep p (by omega) (.inr t)).mp (restrict_two_marks proj hi kill'
    (pair_cut (by omega) hn ho hv hf hg meet cut zero (fun j => (sites j).carried) kill') size t)

theorem private_classes (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i))
    (hn : 113 ≤ n) (sites : ∀ j, Site b F (z j)) (inj : Function.Injective z)
    (size : Fintype.card κ ≤ 2) :
    LinearIndependent ℚ (fun j => quarticClass b (z j)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro w hw t
  obtain ⟨i,hi⟩ := card_pos.mp (lt_trans (by decide : 0 < 1) (sites t).size)
  exact Fintype.linearIndependent_iff.mp (paired_classes ho hu hn (sites t).peak
    (sites t).peak ⟨i,hi,hi⟩ (fun j => (sites j).paired F) inj size) w hw t

theorem private_class_ne_zero (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i))
    (hn : 113 ≤ n) {q : Fin 5 → ℤ} (site : Site b F q) : quarticClass b q ≠ 0 :=
  (private_classes (z:=fun _ : Unit => q) ho hu hn (fun _ => site)
    (fun _ _ _ => Subsingleton.elim _ _) (by simp)).ne_zero ()

assert_kernel_only restrict_two_marks
assert_kernel_only paired_classes
assert_kernel_only private_classes
assert_kernel_only private_class_ne_zero
#print axioms Zakharov.Lattice.paired_classes
end Zakharov.Lattice
