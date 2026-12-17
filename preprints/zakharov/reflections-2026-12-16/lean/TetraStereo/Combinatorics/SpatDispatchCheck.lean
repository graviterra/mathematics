import TetraStereo.Combinatorics.SpatSurround
import TetraStereo.Combinatorics.SpatTriangle
import TetraStereo.Combinatorics.GeoTinyDomain

/-!
# The five-layout dispatch verifier

Each leaf either supplies a direction with at most three integer levels,
an exact side-three projected triangle, or a unimodular change to a
layout with explicit interior certificates.
-/
namespace Zakharov.Slice.Spatial
open Family Finset
variable {m : ℕ} {b : Fin 3 → Row (Fin m)}
abbrev XY := ℤ × ℤ

structure Witness where
  A : XY
  B : XY
  C : XY
  D : XY
  a : ℤ
  c : ℤ
  d : ℤ
  e : ℤ

def Witness.ok (w : Witness) (must : List XY) (q : XY) :=
  decide (w.A ∈ must ∧ w.B ∈ must ∧ w.C ∈ must ∧ w.D ∈ must ∧
    0 < w.a ∧ 0 < w.c ∧ 0 ≤ w.d ∧ 0 ≤ w.e ∧
    0 < (w.A.1-q.1)*(w.B.2-q.2) - (w.A.2-q.2)*(w.B.1-q.1) ∧
    w.a*(w.A.1-q.1)+w.c*(w.B.1-q.1)+w.d*(w.C.1-q.1)+w.e*(w.D.1-q.1)=0 ∧
    w.a*(w.A.2-q.2)+w.c*(w.B.2-q.2)+w.d*(w.C.2-q.2)+w.e*(w.D.2-q.2)=0)

theorem Witness.sound (w : Witness) {must : List XY} {q : XY}
    (seen : ∀ p ∈ must, ∃ i, (b 0 i,b 1 i) = p)
    (h : w.ok must q) : Interior b q.1 q.2 := by
  simp only [ok,decide_eq_true_eq] at h
  obtain ⟨hA,hB,hC,hD,ha,hc,hd,he,rest⟩ := h
  obtain ⟨i,X⟩ := seen _ hA
  obtain ⟨j,Y⟩ := seen _ hB
  obtain ⟨l,Z⟩ := seen _ hC
  obtain ⟨r,W⟩ := seen _ hD
  rw [← X,← Y,← Z,← W] at rest
  exact surround i j l r _ _ _ _ ha hc hd he rest.1 rest.2.1 rest.2.2

def checked (must : List XY) : List Witness → List XY → Bool
  | [],[] => true
  | w::ws,q::qs => w.ok must q && checked must ws qs
  | _,_ => false

theorem checked_sound {must : List XY}
    (seen : ∀ p ∈ must, ∃ i, (b 0 i,b 1 i) = p)
    (ws : List Witness) (qs : List XY) (h : checked must ws qs) :
    ∀ p ∈ qs, Interior b p.1 p.2 := by
  induction ws generalizing qs with
  | nil => cases qs <;> simp_all [checked]
  | cons w ws ih =>
    cases qs with
    | nil => simp [checked] at h
    | cons q qs =>
      simp only [checked,Bool.and_eq_true] at h
      intro p hp
      rcases List.mem_cons.mp hp with rfl|r
      · exact w.sound seen h.1
      · exact ih qs h.2 _ r

def planeMap (M : Move) (p : XY) : XY :=
  (M.apply ![p.1,p.2,0] 0, M.apply ![p.1,p.2,0] 1)

def planar (M : Move) := M.ok && decide (M.a 0 2 = 0 ∧ M.a 1 2 = 0)

theorem planar_eq {M : Move} (h : planar M) (b : Fin 3 → Row (Fin m)) (i : Fin m) :
    (M.rows b 0 i,M.rows b 1 i) = planeMap M (b 0 i,b 1 i) := by
  simp only [planar,Bool.and_eq_true,decide_eq_true_eq] at h
  simp [Move.rows,Move.apply,planeMap,Fin.sum_univ_succ,h.2.1,h.2.2]

theorem ok_of_planar {M : Move} (h : planar M) : M.ok := by
  simp only [planar,Bool.and_eq_true] at h
  exact h.1

def framed (idx : ℕ) (may must : List XY) (ws : List Witness) : Bool :=
  match layouts[idx]? with
  | none => false
  | some (s,e) => may.all (fun p => decide (p ∈ s)) &&
      checked must ws ((0,0)::(1,0)::(0,1)::e)

theorem framed_sound (test : ChartTest) (hf : Full b) (ho : HollowImage b)
    (count : 8 < siteCount b) {idx : ℕ} {may must : List XY} {ws : List Witness}
    (inside : ∀ i, (b 0 i,b 1 i) ∈ may)
    (seen : ∀ p ∈ must, ∃ i, (b 0 i,b 1 i) = p)
    (ok : framed idx may must ws) : solved b := by
  unfold framed at ok
  cases eq : layouts[idx]? with
  | none => simp [eq] at ok
  | some pair =>
    obtain ⟨s,e⟩ := pair
    rw [eq] at ok
    simp only [Bool.and_eq_true] at ok
    have both := ok
    have go := checked_sound seen _ _ both.2
    exact test b hf ho count s e (List.mem_of_getElem? eq)
      (fun i => of_decide_eq_true (List.all_eq_true.mp both.1 _ (inside i)))
      (go (0,0) (by simp)) (go (1,0) (by simp)) (go (0,1) (by simp))
      (fun p hp => go p (by simp [hp]))

inductive Split where
  | cut (q : XY) (l r : Split)
  | thin (M : Move)
  | tri (M : Move)
  | frame (M : Move) (j : ℕ) (ws : List Witness)

def Split.check (may must : List XY) : Split → Bool
  | .cut q l r => l.check (may.filter (· != q)) must && r.check may (q::must)
  | .thin M => planar M && (may.map (planeMap M)).all (fun p => decide (0 ≤ p.1 ∧ p.1 ≤ 2))
  | .tri M =>
    let s := must.map (planeMap M)
    planar M && (decide ((0,0) ∈ s ∧ (3,0) ∈ s ∧ (0,3) ∈ s) &&
      (may.map (planeMap M)).all (fun p => decide (0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+p.2 ≤ 3)))
  | .frame M idx ws => planar M && framed idx (may.map (planeMap M)) (must.map (planeMap M)) ws

private theorem move_in {may : List XY} {M : Move} (pl : planar M)
    (inside : ∀ i, (b 0 i,b 1 i) ∈ may) (i) :
    (M.rows b 0 i,M.rows b 1 i) ∈ may.map (planeMap M) := by
  rw [planar_eq pl]
  exact List.mem_map_of_mem (inside i)

private theorem move_seen {must : List XY} {M : Move} (pl : planar M)
    (seen : ∀ p ∈ must, ∃ i, (b 0 i,b 1 i) = p) :
    ∀ p ∈ must.map (planeMap M), ∃ i, (M.rows b 0 i,M.rows b 1 i) = p := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  obtain ⟨i,rfl⟩ := seen _ hq
  exact ⟨i,planar_eq pl _ _⟩

theorem Split.sound (t : Split) (test : ChartTest) (hf : Full b) (ho : HollowImage b)
    (count : 8 < siteCount b) (may must : List XY)
    (inside : ∀ i, (b 0 i,b 1 i) ∈ may)
    (seen : ∀ p ∈ must, ∃ i, (b 0 i,b 1 i) = p)
    (ok : t.check may must) : solved b := by
  induction t generalizing may must with
  | cut q l r ihl ihr =>
    simp only [check,Bool.and_eq_true] at ok
    by_cases hit : ∃ i, (b 0 i,b 1 i) = q
    · apply ihr _ _ inside _ ok.2
      intro p hp
      rcases List.mem_cons.mp hp with rfl|h
      · exact hit
      · exact seen _ h
    · apply ihl _ _ _ seen ok.1
      intro i
      exact List.mem_filter.mpr ⟨inside i,by
        simp [show (b 0 i,b 1 i) ≠ q from fun e => hit ⟨i,e⟩]⟩
  | thin M =>
    simp only [check,Bool.and_eq_true] at ok
    have good := ok_of_planar ok.1
    apply M.pull good
    apply first_strip (M.full good hf) (M.hollow good ho)
    exact fun i => of_decide_eq_true (List.all_eq_true.mp ok.2 _ (move_in ok.1 inside i))
  | tri M =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨pl,⟨a,f,g⟩,lim⟩ := ok
    have good := ok_of_planar pl
    obtain ⟨i,u⟩ := move_seen pl seen _ a
    obtain ⟨j,v⟩ := move_seen pl seen _ f
    obtain ⟨l,w⟩ := move_seen pl seen _ g
    apply M.pull good
    exact Simplex.triangle (M.full good hf) (M.hollow good ho) (i:=i) (j:=j) (l:=l)
      ⟨congrArg Prod.fst u,congrArg Prod.snd u,congrArg Prod.fst v,congrArg Prod.snd v,
        congrArg Prod.fst w,congrArg Prod.snd w,
        fun r => of_decide_eq_true (List.all_eq_true.mp lim _ (move_in pl inside r))⟩
  | frame M j ws =>
    simp only [check,Bool.and_eq_true] at ok
    have good := ok_of_planar ok.1
    apply M.pull good
    exact framed_sound test (M.full good hf) (M.hollow good ho)
      (by rw [M.siteCount_eq good]; exact count)
      (move_in ok.1 inside) (move_seen ok.1 seen) ok.2

def Dispatched (k : Kind) := ∃ t : Split, t.check (TinyArea.sites k) [] = true

assert_kernel_only Split.sound
end Zakharov.Slice.Spatial
