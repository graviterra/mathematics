import TetraStereo.ZakharovColumns

/-!
# Elimination of large facets by weighted pairs of spokes

Keep an edge if two independent maxima at its endpoints leave enough
mass for a triangle. Repeating the deletion is sound even when the
three maxima come from different extensions of the facet.
-/
namespace Zakharov.Spokes

/-- Spoke states are encoded as 5*x + y. The proof allows all natural numbers. -/
structure Edge where
  src : ℕ
  dst : ℕ
  weight : ℕ

structure Graph where
  ab : List Edge
  bc : List Edge
  ca : List Edge

def Graph.Hit (G : Graph) (cut : ℕ) : Prop :=
  ∃ e ∈ G.ab, ∃ f ∈ G.bc, ∃ g ∈ G.ca,
    e.dst = f.src ∧ f.dst = g.src ∧ g.dst = e.src ∧
    cut ≤ e.weight + f.weight + g.weight

/-- Weight of a face with both its neighbors on the opposite base. -/
def weight (c x y u v : ℕ) := 2*c+x+y+u+v

def Index (x y : ℕ) := 5*x+y

theorem hit_of_extension {G : Graph} {m a b c d x y u v z w n : ℕ}
    (hn : 43 ≤ n) (total : n=m+a+b+c+d+x+y+u+v+z+w)
    {r s t : ℕ}
    (ab : ⟨Index x y, Index u v, r⟩ ∈ G.ab)
    (bc : ⟨Index u v, Index z w, s⟩ ∈ G.bc)
    (ca : ⟨Index z w, Index x y, t⟩ ∈ G.ca)
    (hr : weight b x y u v ≤ r) (hs : weight c u v z w ≤ s)
    (ht : weight d z w x y ≤ t) : G.Hit (2*(43-m-a)) := by
  refine ⟨_,ab,_,bc,_,ca,rfl,rfl,rfl,?_⟩
  unfold weight at *
  change 2*(43-m-a) ≤ r+s+t
  omega

/-- Pack 25 individual upper bounds as base-32 digits. -/
def digit (code i : ℕ) := code / 32^i % 32

structure Bounds where
  left : ℕ
  right : ℕ

def Bounds.good (B : Bounds) (e : Edge) : Bool :=
  e.weight ≤ digit B.left e.src && e.weight ≤ digit B.right e.dst

structure Pass where
  ab : Bounds
  bc : Bounds
  ca : Bounds

def Pass.good (P : Pass) (G : Graph) : Bool :=
  G.ab.all P.ab.good && G.bc.all P.bc.good && G.ca.all P.ca.good

def keep (cut : ℕ) (prev next : Bounds) (e : Edge) : Bool :=
  cut ≤ e.weight + digit prev.right e.src + digit next.left e.dst

def Pass.apply (P : Pass) (G : Graph) (cut : ℕ) : Graph :=
  ⟨G.ab.filter (keep cut P.ca P.bc),
   G.bc.filter (keep cut P.ab P.ca),
   G.ca.filter (keep cut P.bc P.ab)⟩

theorem Bounds.correct {B : Bounds} {e : Edge} {l : List Edge}
    (h : l.all B.good = true) (he : e ∈ l) :
    e.weight ≤ digit B.left e.src ∧ e.weight ≤ digit B.right e.dst := by
  simpa [Bounds.good] using List.all_eq_true.mp h e he

theorem Pass.safe {G : Graph} {P : Pass} {cut : ℕ} (hp : P.good G = true)
    (h : G.Hit cut) : (P.apply G cut).Hit cut := by
  obtain ⟨e,he,f,hf,g,hg,ef,fg,ge,hm⟩ := h
  simp only [Pass.good, Bool.and_eq_true] at hp
  obtain ⟨el,er⟩ := Bounds.correct hp.1.1 he
  obtain ⟨fl,fr⟩ := Bounds.correct hp.1.2 hf
  obtain ⟨gl,gr⟩ := Bounds.correct hp.2 hg
  rw [ef] at er
  rw [fg] at fr
  rw [ge] at gr
  refine ⟨e,List.mem_filter.mpr ⟨he,?_⟩,f,List.mem_filter.mpr ⟨hf,?_⟩,
    g,List.mem_filter.mpr ⟨hg,?_⟩,ef,fg,ge,hm⟩ <;> simp [keep,ef,fg,ge] <;> omega

def rejects (G : Graph) (cut : ℕ) : List Pass → Bool
  | [] => G.ab.isEmpty || G.bc.isEmpty || G.ca.isEmpty
  | p::ps => p.good G && rejects (p.apply G cut) cut ps

theorem rejects_sound {G : Graph} {cut : ℕ} {ps : List Pass}
    (h : rejects G cut ps = true) : ¬ G.Hit cut := by
  induction ps generalizing G with
  | nil =>
    rintro ⟨e,he,f,hf,g,hg,_⟩
    simp [rejects] at h
    rcases h with (h|h)|h
    · simp [h] at he
    · simp [h] at hf
    · simp [h] at hg
  | cons p ps ih =>
    simp only [rejects, Bool.and_eq_true] at h
    exact fun hit => ih h.2 (p.safe h.1 hit)

assert_kernel_only Zakharov.Spokes.hit_of_extension
assert_kernel_only Zakharov.Spokes.rejects_sound

end Zakharov.Spokes
