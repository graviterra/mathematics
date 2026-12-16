import TetraStereo.Combinatorics.GeoClassTrioSpan

/-! # The modular plane data forced by two gains on each patch -/
namespace Zakharov.Family
open Filter Finset Specialize Specialize.Triple
open scoped Classical
variable {d n : ℕ}

/-- One residual height per patch suffices to express every test on
every child. The first two directions can be chosen from a common set
of four lines in the ambient three-dimensional height space. -/
def PlaneData (f : Family (d+3) n) (b : Fin d → Row (Fin n)) (S : Fin 3 → Support (Fin n))
    (T U : Fin 3 → Row (Fin n)) (j : ℕ) (v : Fin 3 → Fin n → ZMod (f.p j)) :=
  (∃ (Y : Fin 3 → Fin n → ZMod (f.p j)) (c : Fin 3 → ZMod (f.p j))
      (P Q : Fin 3 → Fin n → ZMod (f.p j)),
    (∀ g I, OnLines I Y c (P g)) ∧ (∀ g I, OnLines I Y c (Q g)) ∧
    (∀ g I (s : ZMod (f.p j)), OnLines I Y c (fun i => s*v g i)) ∧
    (∀ g, Mix (layers b) (S g) (P g) (Q g) (fun i => (T g i : ZMod (f.p j)))) ∧
    (∀ g, Mix (layers b) (S g) (P g) (Q g) (fun i => (U g i : ZMod (f.p j)))) ∧
    (∀ g, Mix (layers b) (S g) (fun i => (T g i : ZMod (f.p j)))
      (fun i => (U g i : ZMod (f.p j))) (P g)) ∧
    (∀ g, Mix (layers b) (S g) (fun i => (T g i : ZMod (f.p j)))
      (fun i => (U g i : ZMod (f.p j))) (Q g))) ∧
  (∀ g I, (∀ i, I i → S g i) → ∀ r : Row (Fin n),
    (∃ (c : ZMod (f.p j)) (a : Fin (d+3) → ZMod (f.p j)),
      ∀ i, I i → (r i : ZMod (f.p j)) = c + ∑ k, a k * f.X j i k) →
    Via (extra (extra (layers b) (T g)) (U g)) (v g) I r)

theorem plane_data (f : Family (d+3) n) (b : Fin d → Row (Fin n))
    (h : ∀ i, f.data (fun _ => True) (b i))
    (hi : ∀ᶠ j in (u : Filter ℕ), ∀ c : ZMod (f.p j), ∀ a : Fin d → ZMod (f.p j),
      (∀ i, c + ∑ k, a k * (b k i : ZMod (f.p j)) = 0) → c = 0 ∧ ∀ k, a k = 0)
    (S : Fin 3 → Support (Fin n)) (T U : Fin 3 → Row (Fin n))
    (ht : ∀ g, f.data (S g) (T g)) (hu : ∀ g, f.data (S g) (U g))
    (nt : ∀ g, ¬ Span (layers b) (S g) (T g))
    (nu : ∀ g, ¬ Span (extra (layers b) (T g)) (S g) (U g)) :
    ∀ᶠ j in (u : Filter ℕ), ∃ v, f.PlaneData b S T U j v := by
  have big (M : ℕ) : ∀ᶠ j in (u : Filter ℕ), M < f.p j :=
    ((eventually_gt_atTop M).filter_mono (Ultrafilter.of_le _)).mono
      fun j hj => lt_of_lt_of_le hj (f.grows j)
  have miss (g : Fin 3) : ∀ᶠ j in (u : Filter ℕ),
      ¬ ModSpan (f.p j) (layers b) (S g) (T g) :=
    Ultrafilter.eventually_not.mpr (mt (span_iff _ _ _ u f.p f.prime big).mpr (nt g))
  have miss' (g : Fin 3) : ∀ᶠ j in (u : Filter ℕ),
      ¬ ModSpan (f.p j) (extra (layers b) (T g)) (S g) (U g) :=
    Ultrafilter.eventually_not.mpr (mt (span_iff _ _ _ u f.p f.prime big).mpr (nu g))
  have he := eventually_all.mpr (fun g =>
    ((f.affine _ _).mp (ht g)).and (((f.affine _ _).mp (hu g)).and ((miss g).and (miss' g))))
  refine ((f.complements b h hi).and he).mono ?_
  rintro j ⟨⟨y,hy⟩,hj⟩
  letI : Fact (f.p j).Prime := ⟨f.prime j⟩
  have full (I : Support (Fin n)) (r : Row (Fin n))
      (hr : ∃ (c : ZMod (f.p j)) (a : Fin (d+3) → ZMod (f.p j)),
        ∀ i, I i → (r i : ZMod (f.p j)) = c + ∑ k, a k * f.X j i k) :
      ∃ t, Rep (layers b) I y t r := by
    obtain ⟨c,a,ha⟩ := hr
    obtain ⟨t,e,w,hw⟩ := hy (fun i => c + ∑ k, a k * f.X j i k) ⟨c,a,fun _ => rfl⟩
    refine ⟨t,fun k => k.elim e w,fun i hI => ?_⟩
    rw [ha i hI,hw]
    simp [layers,extra,ev]
  choose x hx using fun g => full (S g) (T g) (hj g).1
  choose z hz using fun g => full (S g) (U g) (hj g).2.1
  have ind (g : Fin 3) : Indep (x g) (z g) :=
    (hx g).indep (hz g) (hj g).2.2.1 (hj g).2.2.2
  obtain ⟨Y,c,P,Q,R,hY⟩ := coordinate_planes x z ind
  have eq (g : Fin 3) := (hY g).2.2.2.2
  refine ⟨fun g => ev y (R g),⟨fun k => ev y (Y k),c,fun g => ev y (P g),
    fun g => ev y (Q g),fun g I => (hY g).1.line_one y I,
    fun g I => (hY g).2.1.line_one y I,fun g I s => (hY g).2.2.1.line y I s,?_,?_,?_,?_⟩,?_⟩
  · exact fun g => (hx g).mix ((eq g _).mp (Pair.one _ _))
  · exact fun g => (hz g).mix ((eq g _).mp (Pair.two _ _))
  · exact fun g => (hx g).invert (hz g) ((eq g _).mpr (Pair.one _ _))
  · exact fun g => (hx g).invert (hz g) ((eq g _).mpr (Pair.two _ _))
  · intro g I hI r hr
    obtain ⟨w,hw⟩ := full I r hr
    exact ((hx g).down hI).remaining ((hz g).down hI) hw (hY g).2.2.2.1 (eq g)

assert_kernel_only plane_data
end Zakharov.Family
