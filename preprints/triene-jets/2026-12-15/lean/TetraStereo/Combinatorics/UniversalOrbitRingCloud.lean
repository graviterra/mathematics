import TetraStereo.Combinatorics.UniversalOrbitRingSharp

/-! # Scale-free recovery from a finite metric point cloud

The definitions in `Cloud` take only points and distances. The first test
selects pairs no more than 3/2 times the smallest nonzero spacing. The
second minimizes the endpoint distance of two disjoint selected edges.
On the triene family the sharp segment theorem makes this finite test
equivalent to minimization over whole segments. The recovery theorem
allows an arbitrary metric realization at any common positive scale.
-/
namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.Chain
noncomputable section
variable {Y : Type*} [MetricSpace Y]

namespace Cloud

def Adjacent (S : Set Y) (x y : Y) :=
  x ∈ S ∧ y ∈ S ∧ x ≠ y ∧
    ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 2 * dist x y ≤ 3 * dist u v

def Pair (S : Set Y) (x y : Y) :=
  ∃ u v : Y, Adjacent S x u ∧ Adjacent S y v ∧
    x ≠ y ∧ x ≠ v ∧ u ≠ y ∧ u ≠ v

theorem Pair.symm {S : Set Y} {x y : Y} (h : Pair S x y) : Pair S y x := by
  obtain ⟨u,v,p,q,r,s,t,w⟩ := h
  exact ⟨v,u,q,p,r.symm,t.symm,s.symm,w.symm⟩

def Nearest (S : Set Y) (x y : Y) :=
  Pair S x y ∧ ∀ u v, Pair S u v → dist x y ≤ dist u v

open Classical in
def order (S : Set Y) (x y : Y) : ℕ :=
  if Adjacent S x y then if Nearest S x y then 2 else 1 else 0

end Cloud

variable {n : ℕ} {a b c d : Address n} {f : Address n → Y} {r : ℝ}

/-- The labeling is used only to certify correctness. The input to
`Cloud.order` is the image set, with all labels and elements erased. -/
def cloud (f : Address n → Y) : Set Y := {x | ∃ a, Present a ∧ f a = x}

structure Scaled (f : Address n → Y) (r : ℝ) : Prop where
  pos : 0 < r
  eq : ∀ {a b}, Present a → Present b → dist (f a) (f b) = r * dist (point a) (point b)

namespace Scaled

theorem distinct (s : Scaled f r) (ha : Present a) (hb : Present b) (ne : a ≠ b) :
    f a ≠ f b := by
  apply dist_pos.mp
  rw [s.eq ha hb]
  exact mul_pos s.pos (lt_of_lt_of_le (by norm_num) (separated ha hb ne))

private theorem short (k : Fin n) :
    ∃ u v : Address n, Present u ∧ Present v ∧ u ≠ v ∧ dist (point u) (point v) ≤ 110/100 := by
  have hu : Present (k,0) := present_safe (by decide)
  have hv : Present (k,24) := present_safe (by decide)
  have ne : (k,(0 : Fin 66)) ≠ (k,24) := by simp
  have e : bond (k,0) (k,24) = 1 := by rw [same_bond hu hv]; decide
  have d := (clearance hu hv ne).2
  rw [e] at d
  norm_num [limits] at d
  exact ⟨_,_,hu,hv,ne,by linarith⟩

private theorem long (ha : Present a) (hb : Present b) (ne : a ≠ b) (h : bond a b = 0) :
    173/100 ≤ dist (point a) (point b) := by
  have d := (clearance ha hb ne).1
  rw [h] at d
  apply le_trans _ d
  norm_num [limits]
  split_ifs <;> norm_num

theorem adjacent (s : Scaled f r) (ha : Present a) (hb : Present b) :
    Cloud.Adjacent (cloud f) (f a) (f b) ↔ bond a b ≠ 0 := by
  constructor
  · rintro ⟨_,_,ne,test⟩ e
    have k := long ha hb (fun eq => ne (congrArg f eq)) e
    obtain ⟨u,v,hu,hv,uv,d⟩ := short a.1
    have p := test _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ (s.distinct hu hv uv)
    rw [s.eq ha hb,s.eq hu hv] at p
    linarith only [p,mul_le_mul_of_nonneg_left k s.pos.le,mul_le_mul_of_nonneg_left d s.pos.le,s.pos]
  intro h
  refine ⟨⟨a,ha,rfl⟩,⟨b,hb,rfl⟩,s.distinct ha hb (endpoints h).2.2,?_⟩
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ uv
  have d := separated hu hv (fun e => uv (congrArg f e))
  rw [s.eq ha hb,s.eq hu hv]
  linarith only [mul_le_mul_of_nonneg_left (bonded_length h).1 s.pos.le,
    mul_le_mul_of_nonneg_left d s.pos.le,s.pos]

theorem separate (s : Scaled f r) (ha : Present a) (hb : Present b)
    (h : Cloud.Pair (cloud f) (f a) (f b)) : Separate n (point a) (point b) := by
  obtain ⟨u,v,p,q,e,g,h,i⟩ := h
  obtain ⟨c,hc,rfl⟩ := p.2.1
  obtain ⟨d,hd,rfl⟩ := q.2.1
  exact ⟨a,c,b,d,(s.adjacent ha hc).mp p,(s.adjacent hb hd).mp q,
    fun t => e (congrArg f t),fun t => g (congrArg f t),
    fun t => h (congrArg f t),fun t => i (congrArg f t),
    left_mem_segment _ _ _,left_mem_segment _ _ _⟩

theorem probe_pair (s : Scaled f r) (k : Fin n) (i : Fin 3) :
    Cloud.Pair (cloud f) (f (probe k i).a) (f (probe k i).b) := by
  have distinct : ∀ j : Fin 3, let w := site j
      w.a ≠ w.b ∧ w.a ≠ w.r₁ ∧ w.l₁ ≠ w.b ∧ w.l₁ ≠ w.r₁ := by decide +kernel
  obtain ⟨e,g,h,l⟩ := distinct i
  obtain ⟨ha,hb,_,hu,_,hv⟩ := probe_present k i
  obtain ⟨_,_,u,_,v⟩ := probe_topology k i
  refine ⟨_,_,(s.adjacent ha hu).mpr (by rw [u]; decide),
    (s.adjacent hb hv).mpr (by rw [v]; decide),
    s.distinct ha hb ?_,s.distinct ha hv ?_,s.distinct hu hb ?_,s.distinct hu hv ?_⟩
  · exact fun t => e (congrArg (fun z : Address n => z.2.val) t)
  · exact fun t => g (congrArg (fun z : Address n => z.2.val) t)
  · exact fun t => h (congrArg (fun z : Address n => z.2.val) t)
  exact fun t => l (congrArg (fun z : Address n => z.2.val) t)

theorem nearest (s : Scaled f r) (ha : Present a) (hb : Present b) :
    Cloud.Nearest (cloud f) (f a) (f b) ↔ bond a b = 2 := by
  constructor
  · rintro ⟨p,h⟩
    have g := (s.separate ha hb p).gap
    apply (recover_order ha hb).mp
    apply closest_iff.mpr
    apply g.2
    apply le_antisymm _ g.1
    have le := h _ _ (s.probe_pair a.1 0)
    obtain ⟨hu,hv,_⟩ := probe_present a.1 0
    rw [s.eq ha hb,s.eq hu hv,mul_le_mul_iff_right₀ s.pos] at le
    rw [← probe_sq a.1 0]
    exact pow_le_pow_left₀ dist_nonneg le 2
  intro e
  constructor
  · obtain ⟨u,p,_⟩ := double_iff.mp e
    rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact s.probe_pair _ _
    exact (s.probe_pair _ _).symm
  intro u v h
  obtain ⟨j,k,adjU,adjV,ne⟩ := h
  obtain ⟨c,hc,rfl⟩ := adjU.1
  obtain ⟨d,hd,rfl⟩ := adjV.1
  rw [s.eq ha hb,s.eq hc hd,mul_le_mul_iff_right₀ s.pos]
  exact ((recover_order ha hb).mpr e).2 _ _ (s.separate hc hd ⟨j,k,adjU,adjV,ne⟩)

private theorem max_order (a b : Address n) : bond a b ≤ 2 := by
  have k : ∀ i j : Fin 66, Triple.order i j ≤ 2 := by decide +kernel
  unfold bond
  split
  · split
    · rename_i e
      simpa [forward,e] using k a.2 b.2
    unfold forward
    split_ifs <;> omega
  decide

theorem recover (s : Scaled f r) (ha : Present a) (hb : Present b) :
    Cloud.order (cloud f) (f a) (f b) = bond a b := by
  have le := max_order a b
  classical
  simp only [Cloud.order,s.adjacent ha hb,s.nearest ha hb]
  split_ifs <;> omega

end Scaled

theorem cloud_order (ha : Present a) (hb : Present b) :
    Cloud.order (cloud (n := n) point) (point a) (point b) = bond a b :=
  Scaled.recover (n := n) (f := point) (r := 1) ⟨by norm_num,fun _ _ => by simp⟩ ha hb

assert_kernel_only Scaled.adjacent
assert_kernel_only Scaled.nearest
assert_kernel_only Scaled.recover
assert_kernel_only cloud_order
end
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.Chain
