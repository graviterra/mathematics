import TetraStereo.Combinatorics.GridMetricGate
import TetraStereo.Combinatorics.SeedFunding
import TetraStereo.Combinatorics.RankSup

/-! # Arbitrary normalized copy grids and actual iterated metric sums

Every finite rectangle lies in the closed metric sum. Conversely the
grid covers every strictly higher cut, using only finite disjoint-block
splitting and continuity of directed joins. No atomlessness is needed
for these inclusions or for the recovery by closure from below.
-/
namespace Graviterra.GridMetric
open Filter Topology MeasureTheory Set Replication RankForcing RankForcing.Table
  SignedOrbit SignedSelection CopyGrid BoxTerms
noncomputable section
variable {S : Rules} {ι : Type}

def iter (F : ι → Flag (termRank S)) : List ι → Flag (termRank S)
  | [] => origin (realized S)
  | j :: l => plus (realized S) (F j) (iter F l)

private lemma caught (p : ℚ) :
    ∀ᶠ k : ℕ in atTop, ∃ i ∈ meshIndices k.factorial, (i:ℚ)/k.factorial = p := by
  filter_upwards [eventually_ge_atTop p.den,eventually_ge_atTop p.num.natAbs] with k h b
  obtain ⟨m,em⟩ := Nat.dvd_factorial p.den_pos h
  have hm : m ≠ 0 := by
    intro e
    exact (Nat.factorial_pos k).ne' (by rw [em,e,mul_zero])
  refine ⟨p.num * m,?_,?_⟩
  · have d := Nat.mul_le_mul (b.trans k.self_le_factorial)
      (show m ≤ k.factorial by rw [em]; exact Nat.le_mul_of_pos_left m p.den_pos)
    have a : |p.num * (m:ℤ)| ≤ (k.factorial:ℤ)^2 := by
      rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg m),pow_two,← Int.natCast_natAbs]
      exact_mod_cast d
    rw [memMeshIndices,Finset.mem_Icc]
    exact abs_le.mp a
  rw [em]
  push_cast
  rw [mul_div_mul_right _ _ (by exact_mod_cast hm : (m:ℚ) ≠ 0),p.num_div_den]

private lemma readLe {a b : Term Label 1} (h : Term.Valid a b) :
    interpret S a ≤ interpret S b :=
  (interpretLe S _ _).mpr ((Term.universal S).zeroOfLe ((Term.raw_iff S _ _).mpr h))

private lemma menu (f : ℤ → Term Label 1) (ks : List ℤ)
    {z : (Term.universal S).seqTable.family 1}
    (h : ∀ i, interpret S (f i) ≤ z) : interpret S (meshJoin f ks) ≤ z := by
  induction ks with
  | nil => rw [meshJoin,Seed.bottom]; exact bot_le
  | cons i ks ih => rw [meshJoin,← asSup]; exact sup_le (h i) ih

variable {X : ι → Axis Label} {F : ι → Flag (termRank S)}
  (trace : ∀ i (p : ℚ), (F i).cut p = interpret S (X i p))

include trace in
lemma walkBelow (m q : ℕ) (p v : ℚ) (l : List ι) (a : Term Label 1) :
    interpret S (walk m (pass q p) (l.map X) v a) ≤
      interpret S a ⊓ (iter F l).cut (Real.sqrt q*p-v) := by
  induction l generalizing v a with
  | nil =>
    rw [List.map_nil,walk]
    split
    · rename_i good
      have e := sub_nonpos.mpr ((pass_iff _ _ _).mp good)
      change interpret S a ≤ interpret S a ⊓ (if Real.sqrt q*p-v ≤ 0 then ⊤ else ⊥)
      rw [if_pos e,inf_top_eq]
    · rw [Seed.bottom]; exact bot_le
  | cons j l ih =>
    rw [List.map_cons,walk,iter]
    apply menu
    intro i
    let t := (i:ℚ)/m
    refine (ih (v+t) (.meet a (X j t))).trans ?_
    rw [← asInf,← trace,Rat.cast_add,inf_assoc]
    exact inf_le_inf_left _ (le_plus (by linarith))

def joined (S : Rules) (q : ℕ) (p : ℚ) (xs : List (Axis Label)) (v : ℚ) :=
  ⨆ k : ℕ, interpret S (walk k.factorial (pass q p) xs v (.all 1))

lemma nestedWalk (S : Rules) (q : ℕ) (p : ℚ) (xs : List (Axis Label)) (v : ℚ) :
    Monotone fun k : ℕ => interpret S (walk k.factorial (pass q p) xs v (.all 1)) :=
  fun _ j e => readLe (walks (Nat.factorial_pos j) (Nat.factorial_dvd_factorial e) _ _ _ _)

theorem asJoined (S : Rules) (xs : List (Axis Label)) (p : ℚ) :
    (Term.universal S).seqTable.realize (normalized S xs p) =
      joined S xs.length p xs 0 := by
  let T := Term.universal S
  let a := normalized S xs p
  let U := joined S xs.length p xs 0
  have dense : T.seqTable.Approaches (fun i => T.const (a.val i)) a := T.dense a
  apply le_antisymm
  · change T.seqTable.realize a ≤ U
    rw [← T.seqTable.realize_code U]
    apply T.seqTable.orderClosed dense (T.seqTable.fixed _)
    refine Eventually.of_forall fun k => ?_
    rw [T.seqTable.code_spec]
    change interpret S (grid k.factorial xs p) ≤ joined S xs.length p xs 0
    exact le_iSup (fun i : ℕ => interpret S (grid i.factorial xs p)) k
  · apply iSup_le
    intro k
    apply T.seqTable.orderClosed (T.seqTable.fixed (T.const (a.val k))) dense
    filter_upwards [eventually_ge_atTop k] with i hi
    change interpret S (grid k.factorial xs p) ≤ interpret S (grid i.factorial xs p)
    exact readLe (grid_mono xs p k i hi)

lemma headInto (ind : Independent disjointBoxes S) {b c : Finset ℕ} (d : Disjoint b c)
    {x : Axis Label} (xs : List (Axis Label))
    (ax : ∀ t, Seed.Here b (x t)) (tail : ∀ y ∈ xs, ∀ t, Seed.Here c (y t))
    (q : ℕ) (p v t : ℚ) :
    interpret S (x t) ⊓ joined S q p xs (v+t) ≤ joined S q p (x::xs) v := by
  rw [inf_comm,joined,RankDirected.meetDirected (realized S).strict
    (Term.universal S).ascending (nestedWalk S q p xs (v+t))]
  apply iSup_le
  intro k
  obtain ⟨u,⟨i,hi,copy⟩,ku⟩ := ((caught t).and (eventually_ge_atTop k)).exists
  have split := Seed.splitWalk ind d (ax t) u.factorial (pass q p) xs tail (v+t)
    (b := .all 1) (c := .meet (.all 1) (x t)) trivial (by rw [← asInf,inf_comm])
  refine (inf_le_inf_right _ (nestedWalk S q p xs (v+t) ku)).trans ?_
  rw [inf_comm,← split.2]
  unfold joined
  refine le_iSup_of_le u ?_
  rw [walk]
  have le := Seed.below S (fun h => walk u.factorial (pass q p) xs
    (v+(h:ℚ)/u.factorial) (.meet (.all 1) (x ((h:ℚ)/u.factorial))))
    (meshIndices u.factorial) i hi
  dsimp only at le
  rw [copy] at le
  exact le

variable (ind : Independent disjointBoxes S) {b : ι → Finset ℕ}
  (own : ∀ i p, Seed.Here (b i) (X i p))

include trace ind own in
theorem higher (l : List ι) (dis : l.Pairwise (fun i j => Disjoint (b i) (b j)))
    (q : ℕ) (p v : ℚ) {a : ℝ} (lt : Real.sqrt q*p-v < a) :
    (iter F l).cut a ≤ joined S q p (l.map X) v := by
  classical
  induction l generalizing v a with
  | nil =>
    change (if a ≤ 0 then ⊤ else ⊥) ≤ _
    split
    · rename_i low
      unfold joined
      refine le_iSup_of_le 0 ?_
      rw [List.map_nil,walk,if_pos ((pass_iff q p v).mpr (by linarith)),Seed.full]
    · exact bot_le
  | cons j l ih =>
    obtain ⟨apart,pw⟩ := List.pairwise_cons.mp dis
    let c := l.toFinset.biUnion b
    have sep : Disjoint (b j) c := by
      refine Finset.disjoint_left.mpr fun i hi e => ?_
      obtain ⟨k,hk,r⟩ := Finset.mem_biUnion.mp e
      exact Finset.disjoint_left.mp (apart k (List.mem_toFinset.mp hk)) hi r
    have loc : ∀ y ∈ l.map X, ∀ p, Seed.Here c (y p) := by
      intro y hy p
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hy
      exact Seed.hereMono (fun i hi => Finset.mem_biUnion.mpr
        ⟨k,List.mem_toFinset.mpr hk,hi⟩) (own k p)
    obtain ⟨n,hn⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds (sub_pos.mpr lt))).exists
    change width n < a - (Real.sqrt q*p-v) at hn
    change sumCut (F j).cut (iter F l).cut a ≤ _
    refine iInf_le_of_le n (iSup_le fun r => iSup_le fun t => iSup_le fun good => ?_)
    rw [trace,List.map_cons]
    exact (inf_le_inf_left _ (ih pw (v+r) (a := (t:ℝ)) (by push_cast; linarith))).trans
      (headInto ind sep _ (own j) loc q p v r)

def mean (F : ι → Flag (termRank S)) (l : List ι) :=
  scale (realized S) (Real.sqrt l.length)⁻¹ (iter F l)

def raw (S : Rules) (xs : List (Axis Label)) (p : ℚ) :=
  (Term.universal S).seqTable.realize (normalized S xs p)

theorem meanCut (F : ι → Flag (termRank S)) {l : List ι} (pos : 0 < l.length) (a : ℝ) :
    (mean F l).cut a = (iter F l).cut (Real.sqrt l.length*a) := by
  rw [mean,scaledCut _ _ (by positivity : 0 < (Real.sqrt l.length)⁻¹),div_inv_eq_mul,mul_comm]

include trace in
theorem rawBelow {l : List ι} (pos : 0 < l.length) (p : ℚ) :
    raw S (l.map X) p ≤ (mean F l).cut p := by
  rw [raw,asJoined,List.length_map,meanCut F pos]
  refine iSup_le fun k => ?_
  simpa only [Rat.cast_zero,sub_zero] using
    (walkBelow trace k.factorial l.length p 0 l (.all 1)).trans inf_le_right

include trace ind own in
theorem rawAbove {l : List ι} (pos : 0 < l.length)
    (dis : l.Pairwise (fun i j => Disjoint (b i) (b j))) (p : ℚ) {a : ℝ} (lt : (p:ℝ) < a) :
    (mean F l).cut a ≤ raw S (l.map X) p := by
  rw [raw,asJoined,List.length_map,meanCut F pos]
  apply higher trace ind own l dis
  rw [Rat.cast_zero,sub_zero]
  exact mul_lt_mul_of_pos_left lt (by positivity)

include trace ind own in
/-- Closed reconstruction even for sum distributions with atoms. -/
theorem closedMean {l : List ι} (pos : 0 < l.length)
    (dis : l.Pairwise (fun i j => Disjoint (b i) (b j))) :
    extendQ (raw S (l.map X)) = (mean F l).cut := by
  let A := mean F l
  have closed := closedCuts (realized S) A measurable_fst (xmass (realized S) A A)
  funext t
  apply le_antisymm
  · conv_rhs => rw [← congrFun closed t]
    apply le_sInf
    rintro _ ⟨p,hp,rfl⟩
    refine le_trans ?_ (rawBelow trace pos p)
    exact sInf_le ⟨p,hp,rfl⟩
  apply le_sInf
  rintro _ ⟨p,hp,rfl⟩
  exact rawAbove trace ind own pos dis p hp


lemma fromAbove (μ : Measure ℝ) [IsFiniteMeasure μ] (a : ℝ) :
    Tendsto (fun n => μ.real (Ici (a + width n))) atTop (𝓝 (μ.real (Ioi a))) := by
  let H := fun n => Ici (a + width n)
  have mo : Monotone H := by
    intro i j hij
    have e : width j ≤ width i := one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast add_le_add_left hij (1:ℕ))
    exact Ici_subset_Ici.mpr (add_le_add_right e a)
  have eq : (⋃ n, H n) = Ioi a := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨n,hn⟩
      exact (lt_add_of_pos_right _ (width_pos n)).trans_le hn
    · intro hx
      obtain ⟨n,hn⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (gt_mem_nhds (sub_pos.mpr (show a < x from hx)))).exists
      change width n < x - a at hn
      exact ⟨n,show a+width n ≤ x by linarith⟩
  have lim := tendsto_measure_iUnion_atTop (μ := μ) mo
  rw [eq] at lim
  exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp lim

include trace ind own in
/-- The raw factorial grid can lose mass only on the exact boundary. -/
theorem rawMass {l : List ι}
    (dis : l.Pairwise (fun i j => Disjoint (b i) (b j))) (p : ℚ)
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    (mass : ∀ t, (termRank S).r ((iter F l).cut t) = μ.real (Ici t)) :
    μ.real (Ioi (Real.sqrt l.length * p)) ≤ (termRank S).r (raw S (l.map X) p) := by
  apply le_of_tendsto' (fromAbove μ _)
  intro n
  rw [← mass,raw,asJoined,List.length_map]
  apply (termRank S).mono
  apply higher trace ind own l dis l.length p 0
  rw [Rat.cast_zero,sub_zero]
  exact lt_add_of_pos_right _ (width_pos n)

include trace ind own in
/-- Absence of an atom is needed only at the requested threshold. -/
theorem rawExact {l : List ι} (pos : 0 < l.length)
    (dis : l.Pairwise (fun i j => Disjoint (b i) (b j))) (p : ℚ)
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    (mass : ∀ t, (termRank S).r ((iter F l).cut t) = μ.real (Ici t))
    (atom : μ {Real.sqrt l.length * p} = 0) :
    raw S (l.map X) p = (mean F l).cut p := by
  have le := rawBelow trace pos p
  refine le.eq_of_not_lt fun lt => ((realized S).strict lt).not_ge ?_
  rw [meanCut F pos,mass,measureReal_def,← measure_congr (Ioi_ae_eq_Ici' atom)]
  exact rawMass trace ind own dis p mass

#print axioms rawExact
#print axioms asJoined
#print axioms higher
#print axioms rawAbove
#print axioms closedMean

end
end Graviterra.GridMetric
