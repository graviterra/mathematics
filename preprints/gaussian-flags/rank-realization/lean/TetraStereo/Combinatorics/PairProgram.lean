import TetraStereo.Combinatorics.PairTests
import TetraStereo.Combinatorics.RankAction

/-! Generate the tests for any family of pairs, disjoint products and
renamings. Even an uncountable family contributes only countably many
different finite polynomial tests. No effective enumeration is asserted. -/
namespace Graviterra.PairTests
open MeasureTheory ProbabilityTheory Set BoxTree BoxTerms RankForcing RankForcing.Table
noncomputable section
open Classical
variable {Λ : Type}

structure Program (Λ : Type) where
  products : Products Λ
  rename : Set (Equiv.Perm Λ)
  experiments : PairData Λ → PairData Λ → Measure ℝ → Measure ℝ → Prop

abbrev Check := Poly × Poly
def equal (p q : Poly) : Set Check := {(p,q),(q,p)}

def axisChecks (e : Code Λ) (X : ℚ → Term Λ 1) (α : Measure ℝ) : Set Check :=
  {t | (∃ p q, p ≤ q ∧ t ∈ equal (v e (.meet (X q) (X p))) (v e (X q))) ∨
    ∃ (p : ℚ) (m : ℕ),
      let lo := ⌊m * α.real (Ici (p:ℝ))⌋₊
      let z := Poly.times (.num m) (v e (X p))
      t = (.num lo,z) ∨ t = (z,.num (lo+1))}

def gapTest (p q : Poly) (m : ℕ) : Check :=
  (.times (.num (m*m)) p, .plus (.times (.num (m*m)) q) (.num (4+4*m)))

def checks (e : Code Λ) (A B : PairData Λ) (α β : Measure ℝ) : Set Check :=
  {t | t ∈ axisChecks e A.x α ∨ t ∈ axisChecks e A.y β ∨
    t ∈ axisChecks e B.x α ∨ t ∈ axisChecks e B.y β ∨
    (∃ p q, t ∈ equal (v e (.meet (A.x p) (A.y q))) (v e (.meet (B.x p) (B.y q)))) ∨
    (∃ a b, Built A a ∧ Built B b ∧
      t ∈ equal (v e (.meet a b)) (.times (v e a) (v e b))) ∨
    ∃ (p q : ℚ) (m : ℕ), 0 < m ∧
      let g := v e (.meet (rationalMesh A.x B.x m p) (rationalMesh A.y B.y m q))
      let d := v e (.meet (A.x p) (A.y q))
      t = gapTest g d m ∨ t = gapTest d g m}

def needs (e : Code Λ) (P : Program Λ) : Set Check :=
  {t | Required e P.products t ∨
    (∃ σ ∈ P.rename, ∃ n, ∃ a : Term Λ n, t ∈ equal (v e (Term.rename σ a)) (v e a)) ∨
    ∃ A B α β, P.experiments A B α β ∧ t ∈ checks e A B α β}

def Lists (c : Tests) (s : Set Check) := ∀ t ∈ s, ∃ i, c i = t

theorem make (e : Code Λ) (P : Program Λ) :
    ∃ c : Tests, Lists c (needs e P) ∧ ∀ i, c i ∈ needs e P := by
  letI : Nonempty (needs e P) := ⟨⟨_,Or.inl (.forward (.zero 0))⟩⟩
  obtain ⟨f,h⟩ := exists_surjective_nat (needs e P)
  refine ⟨fun i => (f i).val,fun t ht => ?_,fun i => (f i).property⟩
  obtain ⟨i,hi⟩ := h ⟨t,ht⟩
  exact ⟨i,congrArg Subtype.val hi⟩

variable {e : Code Λ} {c : Tests} {P : Program Λ}

lemma readEqual {p q} (h : Lists c (equal p q)) : Same c p q :=
  ⟨h _ (by simp [equal]), h _ (by simp [equal])⟩

lemma readAxis {X : ℚ → Term Λ 1} {α} (h : Lists c (axisChecks e X α)) :
    Axis e c X α :=
  ⟨fun p q le => readEqual fun t ht => h t (.inl ⟨p,q,le,ht⟩),
    fun p m => ⟨h _ (.inr ⟨p,m,.inl rfl⟩),h _ (.inr ⟨p,m,.inr rfl⟩)⟩⟩

lemma readChecks {A B : PairData Λ} {α β} (h : Lists c (checks e A B α β)) :
    Seen e c A B α β := by
  refine ⟨readAxis fun _ h₁ => h _ (.inl h₁), readAxis fun _ h₂ => h _ (.inr (.inl h₂)),
    readAxis fun _ h₃ => h _ (.inr (.inr (.inl h₃))),
    readAxis fun _ h₄ => h _ (.inr (.inr (.inr (.inl h₄)))),?_,?_,?_⟩
  · intro p q
    exact readEqual fun t ht => h t (.inr (.inr (.inr (.inr (.inl ⟨p,q,ht⟩)))))
  · intro a b ha hb
    exact readEqual fun t ht => h t (.inr (.inr (.inr (.inr (.inr (.inl ⟨a,b,ha,hb,ht⟩))))))
  · intro p q m hm
    constructor
    · exact h _ (.inr (.inr (.inr (.inr (.inr (.inr ⟨p,q,m,hm,.inl rfl⟩))))))
    · exact h _ (.inr (.inr (.inr (.inr (.inr (.inr ⟨p,q,m,hm,.inr rfl⟩))))))

def Meets (P : Program Λ) (R : Term.Rules Λ Term.Valid) : Prop :=
  Independent P.products R ∧ P.rename ⊆ (Term.rankPermutations R : Set (Equiv.Perm Λ)) ∧
    ∀ (A B : PairData Λ) (α β : Measure ℝ) [IsProbabilityMeasure α] [IsProbabilityMeasure β],
      P.experiments A B α β → MemLp id 2 α → MemLp id 2 β →
      ∃ μ : Measure (ℝ × ℝ), IsGaussian μ ∧ μ.map Prod.fst = α ∧ μ.map Prod.snd = β ∧
        Matches R A μ ∧ Matches R B μ

theorem build (h : Lists c (needs e P)) (f : Approximate (caps e) c) :
    ∃ R, Meets P R := by
  have cover : Covers e P.products c := fun t ht => h t (.inl ht)
  have sol := solves _ _ (exactOfApprox _ _ f)
  refine ⟨rules cover sol, rules_product cover sol,?_,?_⟩
  · intro σ hs n a
    exact eqn sol (readEqual fun t ht => h t (.inr (.inl ⟨σ,hs,n,a,ht⟩)))
  intro A B α β _ _ exp hx hy
  have g : Seen e c A B α β :=
    readChecks fun t ht => h t (.inr (.inr ⟨A,B,α,β,exp,ht⟩))
  obtain ⟨a,b,k,i,m⟩ := readPair cover g sol
  exact jointGaussian a b k i m hx hy

/-- If realization fails, a finite set of actual tests already fails
by a positive margin against every bounded rank table. -/
theorem finiteObstruction (e : Code Λ) (P : Program Λ) (bad : ¬ ∃ R, Meets P R) :
    ∃ s : Finset Check, (∀ t ∈ s, t ∈ needs e P) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ x : BoxTree.Table, Bounded (caps e) x →
        ∃ t ∈ s, t.2.read x + δ < t.1.read x := by
  obtain ⟨c,h,only⟩ := make e P
  have nf : ¬ Approximate (caps e) c := fun f => bad (build h f)
  unfold Approximate at nf
  push Not at nf
  obtain ⟨n,w⟩ := nf
  refine ⟨(Finset.range n).image c,?_,1/((n:ℝ)+1),by positivity,?_⟩
  · intro t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact only i
  intro x hx
  obtain ⟨i,hi,g⟩ := w x hx
  exact ⟨_,Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩,g⟩

#print axioms make
#print axioms build
#print axioms finiteObstruction
end
end Graviterra.PairTests
