import TetraStereo.Combinatorics.UniversalAtlasHeight

/-!
# When labelled pairs hide a unique geometry

Keep a noncollinear triangle fixed. Every other site belongs to a pair
with the same three distances to the triangle. Injectivity puts the
two members on opposite sides. If two poses agree on the three rows,
there is exactly one way to match the two members of every pair that
makes the poses congruent by a proper rigid motion. The number and
arrangement of pairs are arbitrary.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Twins
open HexagonStrip HexagonCage Atlas Atlas.Height

variable {I : Type} {a b c : I} {p q : I → V} {s : I → I}

def Allowed (s f : I → I) : Prop := ∀ i, f i = i ∨ f i = s i

structure Family (p : I → V) (a b c : I) (s : I → I) : Prop where
  inj : Function.Injective p
  positive : 0 < area p a b c
  anchor : ∀ i, s i = i ↔ i ∈ [a,b,c]
  pair : ∀ x ∈ [a,b,c], ∀ i, table p x (s i) = table p x i

theorem Family.allowed_rows (h : Family p a b c s) {f : I → I} (ok : Allowed s f) :
    Rows a b c p (p ∘ f) := by
  intro x hx i
  have fx : f x = x := (ok x).elim id fun e => e.trans ((h.anchor x).mpr hx)
  change table p x i = table p (f x) (f i)
  rw [fx]
  rcases ok i with e|e
  · rw [e]
  rw [e,h.pair x hx]

theorem Family.distinct (h : Family p a b c s) {i : I} (ne : s i ≠ i) :
    vol p a b c i ≠ vol p a b c (s i) := by
  classical
  let f := Function.update id i (s i)
  have ok : Allowed s f := by
    intro j
    by_cases e : j = i <;> simp [f,e]
  have fixed (x : I) (hx : x ∈ [a,b,c]) : f x = x := by
    have diff : x ≠ i := fun e => ne ((h.anchor i).mpr (e ▸ hx))
    simp [f,diff]
  intro bad
  have e : table p i (s i) = table (p ∘ f) i (s i) := by
    apply (h.allowed_rows ok).entry h.positive
    change vol p a b c i * vol p a b c (s i) =
      vol p (f a) (f b) (f c) (f i) * vol p (f a) (f b) (f c) (f (s i))
    rw [fixed a (by simp),fixed b (by simp),fixed c (by simp)]
    simp [f,bad,ne]
  have z : p i = p (s i) := by
    simpa [table,f,ne,sq_eq_zero_iff,sub_eq_zero] using e
  exact ne (h.inj z.symm)

theorem Family.opposite (h : Family p a b c s) {i : I} (ne : s i ≠ i) :
    vol p a b c i = -vol p a b c (s i) := by
  have e := (h.allowed_rows (f := s) (fun _ => Or.inr rfl)).squared i
  change vol p a b c i ^ 2 = vol p (s a) (s b) (s c) (s i) ^ 2 at e
  rw [(h.anchor a).mpr (by simp),(h.anchor b).mpr (by simp),(h.anchor c).mpr (by simp)] at e
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp e).resolve_left (h.distinct ne)

theorem Family.unique (h : Family q a b c s) {f g : I → I}
    (hf : Allowed s f) (hg : Allowed s g) (pf : Proper p (q ∘ f)) (pg : Proper p (q ∘ g)) :
    f = g := by
  have fx (x : I) (hx : x ∈ [a,b,c]) : f x = x :=
    (hf x).elim id fun e => e.trans ((h.anchor x).mpr hx)
  have gx (x : I) (hx : x ∈ [a,b,c]) : g x = x :=
    (hg x).elim id fun e => e.trans ((h.anchor x).mpr hx)
  funext i
  have e := (((sameShape_iff a _ _).mpr pf).2 b c i).symm.trans
    (((sameShape_iff a _ _).mpr pg).2 b c i)
  change vol q (f a) (f b) (f c) (f i) = vol q (g a) (g b) (g c) (g i) at e
  rw [fx a (by simp),fx b (by simp),fx c (by simp),
    gx a (by simp),gx b (by simp),gx c (by simp)] at e
  by_cases z : s i = i
  · exact ((hf i).elim id (fun a => a.trans z)).trans ((hg i).elim id (fun a => a.trans z)).symm
  have ne := h.distinct z
  rcases hf i with hi|hi <;> rcases hg i with hj|hj <;> rw [hi,hj] at e ⊢
  · exact (ne e).elim
  exact (ne e.symm).elim

theorem match_unique (hp : Family p a b c s) (hq : Family q a b c s)
    (extra : ∃ i, s i ≠ i) (rows : Rows a b c p q) :
    ∃! f, Allowed s f ∧ Proper p (q ∘ f) := by
  classical
  let f := fun i => if vol p a b c i = vol q a b c i then i else s i
  have ok : Allowed s f := by intro i; unfold f; split <;> simp
  have fe (x : I) (hx : x ∈ [a,b,c]) : f x = x :=
    (ok x).elim id fun e => e.trans ((hq.anchor x).mpr hx)
  have v (i : I) : vol p a b c i = vol (q ∘ f) a b c i := by
    change vol p a b c i = vol q (f a) (f b) (f c) (f i)
    rw [fe a (by simp),fe b (by simp),fe c (by simp)]
    unfold f
    split
    · assumption
    rename_i diff
    have ne : s i ≠ i := by
      intro z
      have hx := (hp.anchor i).mp z
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      apply diff
      rcases hx with rfl|rfl|rfl <;> simp [vol,volumeAt,det] <;> ring
    rw [(sq_eq_sq_iff_eq_or_eq_neg.mp (rows.squared i)).resolve_left diff,hq.opposite ne,neg_neg]
  have metric (i j : I) : table p i j = table (q ∘ f) i j :=
    (rows.trans (hq.allowed_rows ok)).entry hp.positive i j (by rw [v i,v j])
  have fit : Proper p (q ∘ f) := by
    rcases proper_or_neg metric with u|u
    · exact u
    obtain ⟨i,ne⟩ := extra
    have e := ((sameShape_iff a _ _).mpr u).2 b c i
    rw [volume_neg] at e
    change vol p a b c i = -vol (q ∘ f) a b c i at e
    rw [← v] at e
    exact (hp.distinct ne (by linarith only [e,hp.opposite ne])).elim
  exact ⟨f,⟨ok,fit⟩,fun _ h => hq.unique h.1 ok h.2 fit⟩

theorem injective_of_proper (hp : Function.Injective p)
    {f : I → I} (fit : Proper p (q ∘ f)) : Function.Injective f := by
  intro i j e
  have h := ((sameShape_iff i _ _).mpr fit).1 i j
  apply hp
  simpa [e,sq_eq_zero_iff,sub_eq_zero] using h

theorem match_perm [Finite I] (hp : Family p a b c s) (hq : Family q a b c s)
    (extra : ∃ i, s i ≠ i) (rows : Rows a b c p q) :
    ∃! f : Equiv.Perm I, Allowed s f ∧ Proper p (q ∘ f) := by
  obtain ⟨f,⟨ok,fit⟩,uniq⟩ := match_unique hp hq extra rows
  have inj := injective_of_proper hp.inj fit
  let g := Equiv.ofBijective f ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  exact ⟨g,⟨ok,fit⟩,fun e he => Equiv.ext fun x => congrFun (uniq e he) x⟩

assert_kernel_only injective_of_proper
assert_kernel_only match_perm
assert_kernel_only Family.allowed_rows
assert_kernel_only Family.distinct
assert_kernel_only Family.opposite
assert_kernel_only Family.unique
assert_kernel_only match_unique

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Twins
