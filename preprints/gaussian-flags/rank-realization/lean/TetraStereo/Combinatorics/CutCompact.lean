import TetraStereo.Combinatorics.CutGrid
import TetraStereo.Combinatorics.CutDecode

/-! The finite grids need no preselected projective coupling. Each finite
list of constraints gives a nonempty closed set of probability measures
on a single compact space. -/
namespace Graviterra.CutLaw
open MeasureTheory Set Replication
noncomputable section
open Classical

local instance sc : SecondCountableTopology Cuts := by
  apply Topology.IsInducing.subtypeVal.secondCountableTopology
local instance bs : BorelSpace Board := by unfold Board; exact Prod.borelSpace
lemma eventClosed {S : Set Board} (hs : IsClopen S) (a : ℝ) :
    IsClosed {μ : ProbabilityMeasure Board | (μ : Measure Board).real S = a} := by
  let f := BoundedContinuousFunction.indicator S hs
  have h := ProbabilityMeasure.continuous_integral_boundedContinuousFunction f
  have e (μ : ProbabilityMeasure Board) :
      (∫ x, f x ∂(μ : Measure Board)) = (μ : Measure Board).real S := by
    change (∫ x, S.indicator (fun _ => (1:ℝ)) x ∂(μ : Measure Board)) = _
    rw [integral_indicator hs.isOpen.measurableSet,setIntegral_const,smul_eq_mul,mul_one]
  simp_rw [e] at h
  exact isClosed_eq h continuous_const

variable {L : Type*} [Lattice L] [OrderTop L] (R : Rank L)
    (X Y : ℚ → L)

def accept (s : Finset ℚ) : Set (ProbabilityMeasure Board) :=
  {ν | ∀ S P T Z, Cell X s S P → Cell Y s T Z →
    (ν : Measure Board).real (S ×ˢ T) = R.r (P ⊓ Z)}

lemma clopenCell {s S Z} (h : Cell X s S Z) : IsClopen S := by
  rcases h with ⟨rfl,_⟩|⟨p,_,rfl,_⟩
  · exact isClopen_univ
  exact hit_clopen _

lemma closed (s : Finset ℚ) : IsClosed (accept R X Y s) := by
  unfold accept
  simp only [setOf_forall]
  apply isClosed_iInter; intro S
  apply isClosed_iInter; intro P
  apply isClosed_iInter; intro T
  apply isClosed_iInter; intro Z
  apply isClosed_iInter; intro h
  apply isClosed_iInter; intro k
  exact eventClosed ((clopenCell X h).prod (clopenCell Y k)) _

lemma cellMono {s t : Finset ℚ} (e : s ⊆ t) {S Z} (h : Cell X s S Z) : Cell X t S Z :=
  h.imp_right fun ⟨p,hp,g⟩ => ⟨p,e hp,g⟩

lemma anti : Antitone (accept R X Y) :=
  fun _ _ e _ h S P T Z f g => h S P T Z (cellMono _ e f) (cellMono _ e g)

lemma nonempty (rt : R.r ⊤ = 1) (hx : Antitone X) (hy : Antitone Y) (s : Finset ℚ) :
    (accept R X Y s).Nonempty := by
  obtain ⟨ν,hν,f⟩ := grid R X Y hx hy s s ⊤ fun _ _ => le_top
  have total : ν.real univ = 1 := by
    simpa [rt] using (f _ _ (.inl ⟨rfl,rfl⟩)).1
  have prob : IsProbabilityMeasure ν := by
    constructor
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν univ)]
    change ENNReal.ofReal (ν.real univ) = 1
    rw [total,ENNReal.ofReal_one]
  refine ⟨⟨ν,prob⟩,?_⟩
  rintro _ _ T Z (⟨rfl,rfl⟩|⟨p,hp,rfl,rfl⟩) k
  · exact (f T Z k).1
  exact (f T Z k).2.1 p hp

theorem couple (rt : R.r ⊤ = 1) (hx : Antitone X) (hy : Antitone Y) :
    ∃ ν : Measure Board, IsProbabilityMeasure ν ∧
      (∀ p, ν.real (hit p ×ˢ univ) = R.r (X p)) ∧
      (∀ q, ν.real (univ ×ˢ hit q) = R.r (Y q)) ∧
      (∀ p q, ν.real (hit p ×ˢ hit q) = R.r (X p ⊓ Y q)) := by
  have d : Directed (· ⊇ ·) (accept R X Y) :=
    fun i j => ⟨i ⊔ j, anti R X Y le_sup_left, anti R X Y le_sup_right⟩
  obtain ⟨ν,h⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (accept R X Y) d (nonempty R X Y rt hx hy) (fun s => (closed R X Y s).isCompact)
    (closed R X Y)
  replace h := mem_iInter.mp h
  refine ⟨ν,inferInstance,?_,?_,?_⟩
  · intro p
    simpa only [inf_top_eq] using h {p} _ _ _ _ (.inr ⟨p,by simp,rfl,rfl⟩) (.inl ⟨rfl,rfl⟩)
  · intro q
    simpa only [top_inf_eq] using h {q} _ _ _ _ (.inl ⟨rfl,rfl⟩) (.inr ⟨q,by simp,rfl,rfl⟩)
  exact fun p q => h {p,q} _ _ _ _ (.inr ⟨p,by simp,rfl,rfl⟩) (.inr ⟨q,by simp,rfl,rfl⟩)

#print axioms eventClosed
#print axioms couple
end
end Graviterra.CutLaw
