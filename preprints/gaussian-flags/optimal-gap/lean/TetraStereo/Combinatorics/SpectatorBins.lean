import TetraStereo.Combinatorics.Spectator
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! A basis displaying both comparisons can be constructed within each
spectator bin, even when the original frame bases are different. -/
namespace Graviterra.Spectator
open Module SignedRank
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
abbrev Space (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] := Submodule ℝ V

variable {I J : Type*}
def Nested (Z : Space V) (P : I → Space V) : Prop :=
  ∀ i j, Z ⊓ P i ≤ Z ⊓ P j ∨ Z ⊓ P j ≤ Z ⊓ P i

def Covers (Z : Space V) (s : Finset V) (A : Space V) : Prop :=
  Z ⊓ A ≤ Submodule.span ℝ {v | v ∈ s ∧ v ∈ A}

theorem smaller {Z H : Space V} (h : H ≤ Z) {P : I → Space V} (d : Nested Z P) :
    Nested H P := by
  intro i j
  have e (k) : H ⊓ P k = H ⊓ (Z ⊓ P k) := by rw [← inf_assoc, inf_eq_left.mpr h]
  rw [e i, e j]
  exact (d i j).imp (inf_le_inf_left _) (inf_le_inf_left _)

variable [Fintype I] [Fintype J] [FiniteDimensional ℝ V]

theorem chooseLeft (Z : Space V) (P : I → Space V) (h : Nested Z P) (hz : Z ≠ ⊥) :
    ∃ v ∈ Z, v ≠ 0 ∧ ∀ i, v ∈ P i ∨ Z ⊓ P i = ⊥ := by
  classical
  by_cases ex : ∃ i, Z ⊓ P i ≠ ⊥
  · let t := Finset.univ.filter fun i => Z ⊓ P i ≠ ⊥
    have ne : t.Nonempty := by simpa [t,Finset.Nonempty] using ex
    obtain ⟨i,hi,hm⟩ := t.exists_min_image (fun i => finrank ℝ ↥(Z ⊓ P i)) ne
    obtain ⟨v,hv,v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Finset.mem_filter.mp hi).2
    refine ⟨v,hv.1,v0,fun j => ?_⟩
    by_cases e : Z ⊓ P j = ⊥
    · exact Or.inr e
    have le : Z ⊓ P i ≤ Z ⊓ P j := by
      rcases h i j with t'|t'
      · exact t'
      exact (Submodule.eq_of_le_of_finrank_le t' (hm j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩))).ge
    exact Or.inl (le hv).2
  obtain ⟨v,hv,v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
  push Not at ex
  exact ⟨v,hv,v0,fun i => Or.inr (ex i)⟩

theorem chooseRight (Z : Space V) (P : I → Space V) (h : Nested Z P)
    (v : V) (v0 : v ≠ 0) :
    ∃ A : Space V, v ∉ A ∧ ∀ i, v ∈ P i ∨ Z ⊓ P i ≤ A := by
  classical
  by_cases ex : ∃ i, v ∉ P i
  · let t := Finset.univ.filter fun i => v ∉ P i
    have ne : t.Nonempty := by simpa [t,Finset.Nonempty] using ex
    obtain ⟨i,hi,hm⟩ := t.exists_max_image (fun i => finrank ℝ ↥(Z ⊓ P i)) ne
    refine ⟨Z ⊓ P i,fun hv => (Finset.mem_filter.mp hi).2 hv.2,fun j => ?_⟩
    by_cases e : v ∈ P j
    · exact Or.inl e
    right
    rcases h j i with l|l
    · exact l
    exact (Submodule.eq_of_le_of_finrank_le l (hm j
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩))).ge
  push Not at ex
  exact ⟨⊥,by simpa using v0,fun i => Or.inl (ex i)⟩

omit [FiniteDimensional ℝ V] in
theorem slice (Z A : Space V) (v : V) (hv : v ∈ Z) (avoid : v ∉ A) :
    ∃ H : Space V, H < Z ∧ Z ⊓ A ≤ H ∧ Submodule.span ℝ {v} ⊔ H = Z := by
  let L := Submodule.span ℝ {v}
  obtain ⟨C,hc⟩ := (L ⊔ A).exists_isCompl
  have z : L ≤ Z := (Submodule.span_singleton_le_iff_mem ..).mpr hv
  have av : v ∉ A ⊔ C := by
    intro h
    obtain ⟨a,ha,c,cc,e⟩ := Submodule.mem_sup.mp h
    have cl : c ∈ L ⊔ A := by
      rw [show c = v - a by rw [← e]; abel]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton v)))
        (Submodule.mem_sup_right ha)
    have ce := Submodule.disjoint_def.mp hc.disjoint c cl cc
    rw [ce,add_zero] at e
    exact avoid (e ▸ ha)
  refine ⟨(A ⊔ C) ⊓ Z,lt_of_le_not_ge inf_le_right (fun h => av (h hv).1),
    le_inf (inf_le_right.trans le_sup_left) inf_le_left,?_⟩
  change L ⊔ _ = _
  rw [← sup_inf_assoc_of_le _ z, ← sup_assoc, hc.sup_eq_top, top_inf_eq]

omit [FiniteDimensional ℝ V] in
theorem grow [DecidableEq V] {Z H A : Space V} {s : Finset V} {v : V}
    (eq : Submodule.span ℝ {v} ⊔ H = Z) (h : Covers H s A)
    (m : v ∈ A ∨ Z ⊓ A ≤ H) : Covers Z (insert v s) A := by
  have h' : H ⊓ A ≤ Submodule.span ℝ {w | w ∈ insert v s ∧ w ∈ A} :=
    h.trans (Submodule.span_mono fun _ hw => ⟨Finset.mem_insert_of_mem hw.1,hw.2⟩)
  unfold Covers
  rcases m with mem|le
  · have l := (Submodule.span_singleton_le_iff_mem ..).mpr mem
    rw [← eq,sup_inf_assoc_of_le _ l]
    exact sup_le ((Submodule.span_singleton_le_iff_mem ..).mpr
      (Submodule.subset_span ⟨Finset.mem_insert_self _ _,mem⟩)) h'
  exact (le_inf le inf_le_right).trans h'

/-- Two finite chains on any subspace have a common adapted
spanning set with at most the dimension many entries. -/
theorem adapted (P : I → Space V) (Q : J → Space V) (Z : Space V)
    (p : Nested Z P) (q : Nested Z Q) :
    ∃ s : Finset V, s.card ≤ finrank ℝ Z ∧ (∀ v ∈ s, v ∈ Z) ∧
      Covers Z s ⊤ ∧ (∀ i, Covers Z s (P i)) ∧ (∀ j, Covers Z s (Q j)) := by
  classical
  by_cases hz : Z = ⊥
  · subst Z
    exact ⟨∅,by simp,by simp,by simp [Covers],by simp [Covers],by simp [Covers]⟩
  obtain ⟨v,hv,v0,a⟩ := chooseLeft Z P p hz
  obtain ⟨A,ha,b⟩ := chooseRight Z Q q v v0
  obtain ⟨H,hH,ha',e⟩ := slice Z A v hv ha
  obtain ⟨s,sz,sm,top,left,right⟩ := adapted P Q H (smaller hH.le p) (smaller hH.le q)
  refine ⟨insert v s,?_,?_,grow e top (Or.inl Submodule.mem_top),?_,?_⟩
  · exact (Finset.card_insert_le _ _).trans
      (Nat.succ_le_of_lt (lt_of_le_of_lt sz (Submodule.finrank_lt_finrank_of_lt hH)))
  · intro w hw
    rcases Finset.mem_insert.mp hw with rfl|m
    · exact hv
    exact hH.le (sm w m)
  · intro i
    exact grow e (left i) ((a i).imp_right fun z => by rw [z]; exact bot_le)
  · intro j
    exact grow e (right j) ((b j).imp_right fun l => (le_inf inf_le_left l).trans ha')
termination_by finrank ℝ Z
decreasing_by exact Submodule.finrank_lt_finrank_of_lt hH

#print axioms adapted
end
end Graviterra.Spectator

namespace Graviterra.Spectator
open Module SignedRank
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {ι : Type*} [DecidableEq ι] {b : Basis ι ℝ V} {x s : ι → ℝ} {p t : Flag V}

def bin (b : Basis ι ℝ V) (s : ι → ℝ) (z : ℝ) :=
  Submodule.span ℝ (b '' {i | s i = z})

def both (p t : Flag V) : Fin p.levels ⊕ Fin t.levels → Space V := Sum.elim p.U t.U

theorem onCut (a : Shows b p x) (i : Fin p.levels) (k : ι) :
    b k ∈ p.U i ↔ k ∈ a.cut i := by
  rw [a.spans,b.self_mem_span_image]
  rfl

theorem above (a : Shows b p x) (hp : ∀ i, 0 < p.w i)
    {i : Fin p.levels} {k l : ι} (m : b k ∈ p.U i) (n : b l ∉ p.U i) : x l < x k := by
  rw [a.score l,a.score k]
  refine add_lt_add_of_le_of_lt le_rfl (Finset.sum_lt_sum ?_ ?_)
  · intro j _
    by_cases e : l ∈ a.cut j
    · have ek : k ∈ a.cut j := by
        apply (onCut a j k).mp
        rcases le_total i j with h|h
        · exact p.hu h m
        exact (n (p.hu h ((onCut a j l).mpr e))).elim
      simp [e,ek]
    by_cases ek : k ∈ a.cut j <;> simp [e,ek,p.hw]
  exact ⟨i,Finset.mem_univ i,by simp [(onCut a i k).mp m,mt (onCut a i l).mpr n,hp]⟩

theorem columnWitness (a : Shows b p x) (z : ℝ) (i : Fin p.levels) (A : Space V)
    (h : ¬ bin b s z ⊓ p.U i ≤ bin b s z ⊓ A) :
    ∃ k, s k = z ∧ b k ∈ p.U i ∧ b k ∉ A := by
  by_contra! e
  apply h
  refine le_inf inf_le_left ?_
  have eq : bin b s z ⊓ p.U i =
      Submodule.span ℝ (b '' ({k | s k = z} ∩ (a.cut i : Set ι))) := by
    rw [a.spans]
    ext v
    simp only [bin,Submodule.mem_inf,Basis.mem_span_image,Set.subset_inter_iff]
  rw [eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨k,⟨hk,hki⟩,rfl⟩
  exact e k hk ((onCut a i k).mpr hki)

theorem withinFlag (Z : Space V) (p : Flag V) : Nested Z p.U := by
  intro i j
  exact (le_total i j).imp (fun h => inf_le_inf_left Z (p.hu h))
    (fun h => inf_le_inf_left Z (p.hu h))

/-- The old and shifted flags remain nested within each spectator bin. -/
theorem withinBin (a : Shows b p x) (a' : Shows b t (fun i => x i + s i))
    (hp : ∀ i, 0 < p.w i) (ht : ∀ i, 0 < t.w i) (z : ℝ) :
    Nested (bin b s z) (both p t) := by
  have cmp (i : Fin p.levels) (j : Fin t.levels) :
      bin b s z ⊓ p.U i ≤ bin b s z ⊓ t.U j ∨
      bin b s z ⊓ t.U j ≤ bin b s z ⊓ p.U i := by
    by_contra! h
    obtain ⟨k,hk,km,kn⟩ := columnWitness a z i _ h.1
    obtain ⟨l,hl,lm,ln⟩ := columnWitness a' z j _ h.2
    have lt := above a' ht lm kn
    rw [hk,hl] at lt
    exact (not_lt_of_ge (above a hp km ln).le) (lt_of_add_lt_add_right lt)
  rintro (i|i) (j|j)
  · exact withinFlag _ p i j
  · exact cmp i j
  · exact (cmp j i).symm
  · exact withinFlag _ t i j

open scoped Classical in
def sample (p : Flag V) (v : V) : ℝ :=
  p.offset + ∑ i, p.w i * (if v ∈ p.U i then 1 else 0)

/-- Evaluate a flag at a nonzero vector by the lowest score in its support. -/
theorem sample_min (a : Shows b p x) (hp : ∀ i, 0 < p.w i)
    {v : V} {k : ι} (m : k ∈ (b.repr v).support)
    (h : ∀ l ∈ (b.repr v).support, x k ≤ x l) : sample p v = x k := by
  classical
  have e (i : Fin p.levels) : v ∈ p.U i ↔ k ∈ a.cut i := by
    rw [a.spans,b.mem_span_image]
    refine ⟨fun h' => h' m,fun mk l ml => ?_⟩
    change l ∈ a.cut i
    by_contra n
    exact (not_lt_of_ge (h l ml)) (above a hp ((onCut a i k).mpr mk)
      (mt (onCut a i l).mp n))
  rw [a.score]
  simp only [sample,e]

theorem sample_shift (a : Shows b p x) (a' : Shows b t (fun i => x i + s i))
    (hp : ∀ i, 0 < p.w i) (ht : ∀ i, 0 < t.w i)
    {z : ℝ} {v : V} (m : v ∈ bin b s z) (ne : v ≠ 0) :
    sample t v = sample p v + z := by
  have h : (b.repr v).support.Nonempty := Finsupp.support_nonempty_iff.mpr
    (fun e => ne (b.repr.injective (by rw [map_zero]; exact e)))
  have hz (l) (ml : l ∈ (b.repr v).support) : s l = z := b.mem_span_image.mp m ml
  obtain ⟨k,mk,lo⟩ := Finset.exists_min_image _ x h
  have lo' (l) (ml : l ∈ (b.repr v).support) : x k + s k ≤ x l + s l := by
    rw [hz k mk,hz l ml]
    exact add_le_add (lo l ml) le_rfl
  rw [sample_min a hp mk lo, sample_min a' ht mk lo',hz k mk]

#print axioms withinBin
#print axioms sample_shift
end
end Graviterra.Spectator

namespace Graviterra.Spectator
open Module SignedRank
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {ι : Type*} {b : Basis ι ℝ V} {s : ι → ℝ}

def Spans (T : Finset V) (A : Space V) : Prop :=
  A ≤ Submodule.span ℝ {v | v ∈ T ∧ v ∈ A}

theorem glue [DecidableEq V] {S : ℝ → Finset V} {bins : Finset ℝ}
    (hm : ∀ i, s i ∈ bins) {A : Space V} {cut : Set ι}
    (disp : A = Submodule.span ℝ (b '' cut)) (cover : ∀ z, Covers (bin b s z) (S z) A) :
    Spans (bins.biUnion S) A := by
  unfold Spans
  refine disp.le.trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨i,hi,rfl⟩
  have m : b i ∈ bin b s (s i) ⊓ A := by
    refine ⟨Submodule.subset_span ⟨i,rfl,rfl⟩,?_⟩
    rw [disp]
    exact Submodule.subset_span ⟨i,hi,rfl⟩
  exact (Submodule.span_mono (R := ℝ) (fun v (hv : v ∈ {v | v ∈ S (s i) ∧ v ∈ A}) =>
    show v ∈ {v | v ∈ bins.biUnion S ∧ v ∈ A} from
    ⟨Finset.mem_biUnion.mpr ⟨s i,hm i,hv.1⟩,hv.2⟩)) ((cover (s i)) m)

theorem dimBins [Fintype ι] (b : Basis ι ℝ V) {bins : Finset ℝ}
    (hm : ∀ i, s i ∈ bins) :
    ∑ z ∈ bins, finrank ℝ (bin b s z) = finrank ℝ V := by
  have e (z) : finrank ℝ (bin b s z) = (Finset.univ.filter (fun i => s i = z)).card := by
    have eq : {i | s i = z} = ((Finset.univ.filter fun i => s i = z) : Set ι) := by ext i; simp
    rw [bin, eq, columns]
  simp only [e,finrank_eq_card_basis b]
  rw [← Finset.card_univ]
  exact (Finset.card_eq_sum_card_fiberwise (f := s) (s := Finset.univ) (t := bins)
    fun i _ => hm i).symm

theorem makeBasis (T : Finset V) (small : T.card ≤ finrank ℝ V) (top : Spans T ⊤) :
    ∃ B : Basis (↥T) ℝ V, ∀ i, B i = i.val := by
  let f : (↥T) → V := Subtype.val
  have sp : ⊤ ≤ Submodule.span ℝ (Set.range f) := by
    refine top.trans (Submodule.span_mono ?_)
    exact fun v hv => ⟨⟨v,hv.1⟩,rfl⟩
  have li : LinearIndependent ℝ f := by
    apply linearIndependent_of_top_le_span_of_card_le_finrank sp
    rw [Fintype.card_coe]
    exact small
  exact ⟨Basis.mk li sp,fun i => Basis.mk_apply _ _ i⟩

def display [DecidableEq V] {T : Finset V} (B : Basis (↥T) ℝ V) (val : ∀ i, B i = i.val)
    {p : Flag V} (cover : ∀ i, Spans T (p.U i)) :
    Shows B p (fun i => sample p (B i)) := by
  classical
  refine ⟨fun j => Finset.univ.filter (fun i => B i ∈ p.U j),?_,?_⟩
  · intro j
    apply le_antisymm
    · refine (cover j).trans (Submodule.span_mono ?_)
      rintro v ⟨hv,mv⟩
      exact ⟨⟨v,hv⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [val]; exact mv⟩,val _⟩
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact (Finset.mem_filter.mp hi).2
  · intro i
    simp [sample]

#print axioms glue
#print axioms makeBasis
#print axioms display
end
end Graviterra.Spectator

namespace Graviterra.Spectator
open Module SignedRank
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι κ : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
variable {b : Basis ι ℝ V} {c : Basis κ ℝ V} {p q t u : Flag V}
  {x s : ι → ℝ} {y r : κ → ℝ}

theorem common (a : Shows b p x) (a' : Shows b t (fun i => x i + s i))
    (d : Shows c q y) (d' : Shows c u (fun j => y j + r j))
    (hp : ∀ i, 0 < p.w i) (ht : ∀ i, 0 < t.w i)
    (hq : ∀ i, 0 < q.w i) (hu : ∀ i, 0 < u.w i)
    (same : ∀ z, bin b s z = bin c r z) :
    ∃ T : Finset V, T.card ≤ finrank ℝ V ∧ Spans T ⊤ ∧
      (∀ i, Spans T (p.U i)) ∧ (∀ i, Spans T (t.U i)) ∧
      (∀ j, Spans T (q.U j)) ∧ (∀ j, Spans T (u.U j)) ∧
      (∀ v ∈ T, ∃ z, v ∈ bin b s z) := by
  classical
  have n (z) : Nested (bin b s z) (both q u) := by
    rw [same]
    exact withinBin d d' hq hu z
  choose S small belongs top left right using fun z =>
    adapted (both p t) (both q u) (bin b s z) (withinBin a a' hp ht z) (n z)
  let bins := Finset.univ.image s ∪ Finset.univ.image r
  have l (i) : s i ∈ bins := Finset.mem_union_left _
    (Finset.mem_image_of_mem s (Finset.mem_univ _))
  have h (j) : r j ∈ bins := Finset.mem_union_right _
    (Finset.mem_image_of_mem r (Finset.mem_univ _))
  have other (z) (j) : Covers (bin c r z) (S z) (both q u j) := by
    rw [← same]
    exact right z j
  refine ⟨bins.biUnion S,?_,?_,?_,?_,?_,?_,?_⟩
  · exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum (fun z _ => small z)).trans
      (dimBins b l).le)
  · exact glue (b := b) (cut := Set.univ) l (by rw [Set.image_univ,b.span_eq]) top
  · exact fun i => glue l (a.spans i) (fun z => left z (.inl i))
  · exact fun i => glue l (a'.spans i) (fun z => left z (.inr i))
  · exact fun j => glue h (d.spans j) (fun z => other z (.inl j))
  · exact fun j => glue h (d'.spans j) (fun z => other z (.inr j))
  · intro v hv
    obtain ⟨z,_,hz⟩ := Finset.mem_biUnion.mp hv
    exact ⟨z,belongs z v hz⟩

/-- Two displays on different bases suffice. Only their spectator
subspaces have to agree, including all multiplicities. -/
theorem cancelSeparate (a : Shows b p x) (a' : Shows b t (fun i => x i + s i))
    (d : Shows c q y) (d' : Shows c u (fun j => y j + r j))
    (hp : ∀ i, 0 < p.w i) (ht : ∀ i, 0 < t.w i)
    (hq : ∀ i, 0 < q.w i) (hu : ∀ i, 0 < u.w i)
    (same : ∀ z : ℝ, Submodule.span ℝ (b '' {i | s i = z}) =
      Submodule.span ℝ (c '' {j | r j = z})) : dist2 t u = dist2 p q := by
  classical
  obtain ⟨T,small,top,cp,ct,cq,cu,mem⟩ := common a a' d d' hp ht hq hu same
  obtain ⟨B,val⟩ := makeBasis T small top
  let shift := fun i => sample t (B i) - sample p (B i)
  have e (i) : sample t (B i) = sample p (B i) + shift i := by
    unfold shift
    ring
  have f (i) : sample u (B i) = sample q (B i) + shift i := by
    obtain ⟨z,m⟩ := mem (B i) (by rw [val]; exact i.property)
    have m' : B i ∈ bin c r z := by rw [show bin c r z = bin b s z from (same z).symm]; exact m
    unfold shift
    rw [sample_shift a a' hp ht m (B.ne_zero i),sample_shift d d' hq hu m' (B.ne_zero i)]
    ring
  refine cancel (display B val cp) (display B val cq) shift ?_ ?_
  · rw [← funext e]
    exact display B val ct
  · rw [← funext f]
    exact display B val cu

#print axioms common
#print axioms cancelSeparate
end
end Graviterra.Spectator
