import TetraStereo.Combinatorics.GeoFlagIncidence
import TetraStereo.Combinatorics.GeoFlagCut

/-! # Plane data with a distinguished parent row -/
namespace Zakharov.Specialize.Triple
open Finset
open scoped Classical
variable {ι κ : Type} [Fintype κ] {p : ℕ} [Fact p.Prime]
  {Y : Fin 3 → E (ZMod p)} {x : E (ZMod p)}

theorem Short.allowed (h : Short Y x) (y : Fin 3 → ι → ZMod p) (s : ZMod p) :
    Allowed (fun k => ev y (Y k)) (fun i => s * ev y x i) := by
  by_cases h0 : s = 0
  · subst s
    simpa using Allowed.zero (fun k => ev y (Y k))
  rcases h with ⟨j,k,rfl|rfl⟩
  · exact ⟨(j,k,false),s⁻¹,inv_ne_zero h0,fun i => by simp [coeff,inv_mul_cancel_left₀ h0]⟩
  · refine ⟨(j,k,true),s⁻¹,inv_ne_zero h0,fun i => ?_⟩
    simp [coeff,inv_mul_cancel_left₀ h0,sub_mul,sum_sub_distrib,ev,Pi.sub_apply]

theorem Short.unit (h : Short Y x) (y : Fin 3 → ι → ZMod p) :
    Allowed (fun k => ev y (Y k)) (ev y x) := by simpa using h.allowed y 1

theorem outside_pair {B : κ → ι → ℤ} {I : ι → Prop} {T U : ι → ℤ}
    {y : Fin 3 → ι → ZMod p} {z : E (ZMod p)}
    (ht : Rep B I y x T) (hu : Rep B I y z U) (ne : x ≠ 0)
    (nu : ¬ModSpan p (extra B T) I U) : Indep x z := by
  obtain ⟨a,ha⟩ := ht
  obtain ⟨b,hb⟩ := hu
  refine ⟨ne,fun t he => ?_⟩
  apply nu
  refine ⟨fun j => j.elim t (fun k => b k-t*a k),fun i hi => ?_⟩
  simp only [Fintype.sum_option,extra,Option.elim,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
  rw [hb i hi,ha i hi,he]
  simp only [ev,Pi.smul_apply,smul_eq_mul,mul_assoc,←mul_sum]
  ring
end Zakharov.Specialize.Triple

namespace Zakharov.Family
open Filter Finset Specialize Specialize.Triple
open scoped Classical
variable {d n : ℕ}

def FlagData (f : Family (d+3) n) (b : Fin d → Row (Fin n)) (S : Fin 4 → Support (Fin n))
    (J : Support (Fin n)) (r : Row (Fin n)) (T U : Fin 4 → Row (Fin n))
    (j : ℕ) (v : Fin 4 → Fin n → ZMod (f.p j)) :=
  (∃ (Y : Fin 3 → Fin n → ZMod (f.p j)) (P Q : Fin 4 → Fin n → ZMod (f.p j)),
    (∃ a : Option (Fin d) → ZMod (f.p j), ∀ i, J i →
      (r i : ZMod (f.p j)) = Y 2 i + ∑ k, a k * layers b k i) ∧
    (∀ g, Allowed Y (P g)) ∧ (∀ g, Allowed Y (Q g)) ∧
    (∀ g (s : ZMod (f.p j)), Allowed Y (fun i => s*v g i)) ∧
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

theorem flag_data (f : Family (d+3) n) (b : Fin d → Row (Fin n))
    (h : ∀ i, f.data (fun _ => True) (b i))
    (hi : ∀ᶠ j in (u : Filter ℕ), ∀ c : ZMod (f.p j), ∀ a : Fin d → ZMod (f.p j),
      (∀ i, c + ∑ k, a k * (b k i : ZMod (f.p j)) = 0) → c = 0 ∧ ∀ k, a k = 0)
    (S : Fin 4 → Support (Fin n)) (J : Support (Fin n)) (r : Row (Fin n))
    (T U : Fin 4 → Row (Fin n)) (hr : f.data J r) (nr : ¬ Span (layers b) J r)
    (sub : ∀ g : Fin 4, 2 ≤ g → ∀ i, S g i → J i)
    (child : ∀ g : Fin 4, 2 ≤ g → T g = r)
    (gain : ∀ g, f.data (S g) (T g) ∧ f.data (S g) (U g) ∧
      (g < 2 → ¬ Span (layers b) (S g) (T g)) ∧ ¬ Span (extra (layers b) (T g)) (S g) (U g))
    (sep : f.FlagSeparated b S J r T U) :
    ∀ᶠ j in (u : Filter ℕ), ∃ v, f.FlagData b S J r T U j v := by
  have big (M : ℕ) : ∀ᶠ j in (u : Filter ℕ), M < f.p j :=
    ((eventually_gt_atTop M).filter_mono (Ultrafilter.of_le _)).mono
      fun j hj => lt_of_lt_of_le hj (f.grows j)
  have miss (g : Fin 4) : ∀ᶠ j in (u : Filter ℕ),
      g < 2 → ¬ ModSpan (f.p j) (layers b) (S g) (T g) := by
    by_cases hg : g < 2
    · have h0 : ∀ᶠ j in (u : Filter ℕ), ¬ ModSpan (f.p j) (layers b) (S g) (T g) :=
        Ultrafilter.eventually_not.mpr (mt (span_iff _ _ _ u f.p f.prime big).mpr ((gain g).2.2.1 hg))
      exact h0.mono fun _ e _ => e
    · exact Eventually.of_forall fun _ e => (hg e).elim
  have miss' (g : Fin 4) : ∀ᶠ j in (u : Filter ℕ),
      ¬ ModSpan (f.p j) (extra (layers b) (T g)) (S g) (U g) :=
    Ultrafilter.eventually_not.mpr (mt (span_iff _ _ _ u f.p f.prime big).mpr (gain g).2.2.2)
  have mr : ∀ᶠ j in (u : Filter ℕ), ¬ ModSpan (f.p j) (layers b) J r :=
    Ultrafilter.eventually_not.mpr (mt (span_iff _ _ _ u f.p f.prime big).mpr nr)
  have he := eventually_all.mpr (fun g =>
    ((f.affine _ _).mp (gain g).1).and (((f.affine _ _).mp (gain g).2.1).and ((miss g).and (miss' g))))
  refine ((f.complements b h hi).and (he.and (((f.affine _ _).mp hr).and (mr.and sep)))).mono ?_
  rintro j ⟨⟨y,hy⟩,hj,⟨cr,ar,ear⟩,mrj,sj⟩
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
  let W (i : Fin n) := cr + ∑ k, ar k * f.X j i k
  obtain ⟨v,e,w,hw⟩ := hy W ⟨cr,ar,fun _ => rfl⟩
  let a (k : Option (Fin d)) := k.elim e w
  have evw (i : Fin n) : W i = ev y v i + ∑ k, a k * layers b k i := by
    rw [hw]
    simp [layers,extra,ev,a]
  have repr (i : Fin n) (hi : J i) : (r i : ZMod (f.p j)) = ev y v i + ∑ k, a k * layers b k i :=
    (ear i hi).trans (evw i)
  have vn : v ≠ 0 := fun hv => mrj ⟨a,fun i hi => by simpa [ev,hv] using repr i hi⟩
  have first (g : Fin 4) : ∃ t, Rep (layers b) (S g) y t (T g) ∧
      t ≠ 0 ∧ (2 ≤ g → t = v) := by
    by_cases hg : 2 ≤ g
    · rw [child g hg]
      exact ⟨v,⟨a,fun i hi => repr i (sub g hg i hi)⟩,vn,fun _ => rfl⟩
    obtain ⟨t,d',dhe⟩ := full (S g) (T g) (hj g).1
    exact ⟨t,⟨d',dhe⟩,fun ht => (hj g).2.2.1 (by omega)
      ⟨d',fun i hi => by simpa [ev,ht] using dhe i hi⟩,fun h => (hg h).elim⟩
  choose x hx xn ch using first
  choose z hz using fun g => full (S g) (U g) (hj g).2.1
  have ind (g : Fin 4) := outside_pair (hx g) (hz g) (xn g) (hj g).2.2.2
  have ns : ¬∀ g : Fin 4, g < 2 → Pair (x g) (z g) v := by
    intro hr'
    apply sj
    refine ⟨W,⟨cr,ar,fun _ => rfl⟩,fun i hi => (ear i hi).symm,fun g hg => ?_⟩
    obtain ⟨t,u,k,hk⟩ := (hx g).invert (hz g) (hr' g hg)
    refine ⟨t,u,fun l => k l + a l,fun i hi => ?_⟩
    simp only [evw,hk i hi,add_mul,sum_add_distrib,add_assoc]
  obtain ⟨Y,P,Q,R,hz',hY⟩ := flag_position x z ind ch ns
  have eq (g : Fin 4) := (hY g).2.2.2.2
  refine ⟨fun g => ev y (R g),⟨fun k => ev y (Y k),fun g => ev y (P g),
    fun g => ev y (Q g),⟨a,?_⟩,fun g => (hY g).1.unit y,
    fun g => (hY g).2.1.unit y,fun g s => (hY g).2.2.1.allowed y s,?_,?_,?_,?_⟩,?_⟩
  · exact fun i hi => by simpa only [hz'] using repr i hi
  · exact fun g => (hx g).mix ((eq g _).mp (Pair.one _ _))
  · exact fun g => (hz g).mix ((eq g _).mp (Pair.two _ _))
  · exact fun g => (hx g).invert (hz g) ((eq g _).mpr (Pair.one _ _))
  · exact fun g => (hx g).invert (hz g) ((eq g _).mpr (Pair.two _ _))
  · intro g I hI r hr
    obtain ⟨w,hw⟩ := full I r hr
    exact ((hx g).down hI).remaining ((hz g).down hI) hw (hY g).2.2.2.1 (eq g)

assert_kernel_only flag_data
end Zakharov.Family
