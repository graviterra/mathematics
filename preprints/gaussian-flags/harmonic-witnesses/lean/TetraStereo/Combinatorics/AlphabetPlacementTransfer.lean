import TetraStereo.Combinatorics.AlphabetPlacementVariance

/-!
# Placed codes for every signed path, including literal zero

A zero observed path can have an arbitrarily early injective time.
Using such a time to drop the hidden index may introduce a spurious
score. Choose zero as the injective time in this case. Both placed
readings then equal the origin exactly, before taking any limit.
-/
namespace Graviterra.AlphabetPlacement
open Alphabet GridMetric Replication Real SignedOrbit SignedSelection Expression Filter
open scoped Classical Topology
noncomputable section

variable {A B X : Type} {v : ℝ → A → X} {first : ℝ}
  {L : Type} [CompleteLattice L] {R : Rank L} {G : Geometry R}

theorem ZeroPath.pull (z : ZeroPath v) (e : B ≃ A) : ZeroPath (fun t => v t ∘ e) :=
  fun _ _ ne => z _ _ (fun g => ne (e.injective g))

theorem ZeroPath.late (z : ZeroPath v) {t : ℝ} (ht : 0 < t) (a b : A) : v t a = v t b := by
  by_contra e
  exact ht.not_ge ((z _ _ (fun k => e (congrArg _ k)) _).mp e)

def startTime (v : ℝ → A → X) (first : ℝ) := if ZeroPath v then 0 else first

theorem LossPath.adjust (h : LossPath v first) : LossPath v (startTime v first) := by
  rw [startTime]
  split
  next z =>
    refine ⟨h.grows,?_,h.late,h.left⟩
    intro a b eq
    by_contra ne
    exact ((z a b ne _).mpr le_rfl) eq
  next => exact h

theorem Format.zeroCoded (C : Format) {v : ℝ → C.space → X} (z : ZeroPath v) (n w : ℕ) :
    ZeroPath (C.coded n w v 0) := by
  intro a b ne t
  let u := fun x : C.storage n w => observeCode C.pos (v t) n x.1
  have late : 0 < t → u a = u b := fun ht => funext fun _ => z.late ht _ _
  have r := zero_detail t (u a) (u b) a b late (congrArg u)
  exact ⟨fun e => le_of_not_gt (fun ht => e (r.mpr fun q => False.elim (ht.not_ge q))),
    fun le eq => ne (r.mp eq le)⟩

theorem Readings.atZero [Fintype A] [Nonempty A] (M : Readings G A) (h : LossPath v first)
    (z : ZeroPath v) {S : Finset ℝ} (s : Schedule S) (c : Covers S v) (n : ℕ) :
    (M.chart h).read (s.form.normed n) = origin G := by
  apply (sq_sep G _ _).mp
  rw [ChainReading.energy,gramNorm,h.exactEnergy s s c c le_rfl,h.energyZero z,zero_div]

namespace Diagram
variable {d : ℕ} {q : Fin d → ℕ} (D : Diagram q)
  {f : ∀ n, ∀ j : Index q, D.source n j.1 ≃ D.target n j}
  (P : ∀ n, Layout q (D.source n) (D.target n) (f n)) (j : Index q)
  (M : ∀ n, Readings G (Cube ((P n).src j.1)))
  {v : ℝ → (D.toFormat j).space → X} {first : ℝ}

theorem zeroFlags (h : LossPath v 0) (z : ZeroPath v) (s : Schedule (events v 0)) (n : ℕ) :
    D.leftFlag P j M h s.form n = origin G ∧ D.rightFlag P j M h s.form n = origin G := by
  have ⟨l,r⟩ := D.commonEvents (P n) j h
  exact ⟨(M n).atZero (D.before P j h n)
      (((D.fromFormat j).zeroCoded (z.pull (D.move j.1 j.2)) n (D.width n j.1)).pull
        ((P n).left j.1)) s l n,
    (M n).atZero (D.after P j h n)
      (((D.toFormat j).zeroCoded z n (D.width n j.1)).pull (D.transported (P n) j)) s r n⟩

theorem varianceLimit (h : LossPath v first) (s : Schedule (events v first)) :
    Tendsto (fun n => sq G (D.leftFlag P j M h s.form n) (origin G))
      atTop (𝓝 (pathEnergy v)) ∧
    Tendsto (fun n => sq G (D.rightFlag P j M h s.form n) (origin G))
      atTop (𝓝 (pathEnergy v)) := by
  haveI : Nonempty (D.toFormat j).space := ⟨fun i => ⟨0,(D.toFormat j).pos i⟩⟩
  rw [← h.exactEnergy s s h.covers h.covers (min_le_left first 0)]
  exact D.energyLimit P j M h s.form

theorem allCuts (u : ∀ n, 0 < n → D.uniformError (P n))
    (h : LossPath v first) (s : Schedule (events v (startTime v first))) :
    ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, ∀ a,
      cutGap (D.leftFlag P j M h.adjust s.form (2^k))
        (D.rightFlag P j M h.adjust s.form (2^k)) a ≤ C * rate^k := by
  have general {b : ℝ} (g : LossPath v b) (ok : ZeroPath v → b = 0)
      (p : Schedule (events v b)) :
      ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, ∀ a,
        cutGap (D.leftFlag P j M g p.form (2^k))
          (D.rightFlag P j M g p.form (2^k)) a ≤ C * rate^k := by
    by_cases z : ZeroPath v
    · obtain rfl := ok z
      refine ⟨0,Eventually.of_forall fun k a => ?_⟩
      have ⟨l,r⟩ := D.zeroFlags P j M g z p (2^k)
      simp [cutGap,l,r,two_mul]
    · haveI : Nonempty (D.toFormat j).space := ⟨fun i => ⟨0,(D.toFormat j).pos i⟩⟩
      have hp : 0 < gram (overlap v (min b 0)) p.form p.form := by
        rw [g.exactEnergy p p g.covers g.covers (min_le_left b 0)]
        exact g.energyPos z
      exact ⟨_,D.geometric P j M u g p hp⟩
  exact general h.adjust (fun z => if_pos z) s

end Diagram
#print axioms LossPath.adjust
#print axioms Format.zeroCoded
#print axioms Readings.atZero
#print axioms Diagram.zeroFlags
#print axioms Diagram.varianceLimit
#print axioms Diagram.allCuts
end
end Graviterra.AlphabetPlacement
