import TetraStereo.Combinatorics.LeapBoolLower

/-! # Disjoint partitions by Boolean subcubes inside coordinate faces -/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.Paired

open Finset Nat

variable {b n d : ℕ}

abbrev Region (b : ℕ) := Word b → Prop

def Box (B : Region b) := ∀ x y, B x → B y → ∀ i, B (put x i (y i))

def Packs (A : Region b) (r : ℕ) : Prop :=
  ∃ S : Finset (Region b), S.card ≤ r ∧ (∀ B ∈ S, Box B) ∧
    (∀ x, A x ↔ ∃ B ∈ S, B x) ∧
    ∀ B ∈ S, ∀ C ∈ S, ∀ x, B x → C x → B = C

def inFace (s : Finset (Fin b)) (x y : Word b) := ∀ i ∉ s, y i = x i
def inside (A : Region b) (s : Finset (Fin b)) (x : Word b) : Region b :=
  fun y => A y ∧ inFace s x y

def toggle (x : Word b) (i : Fin b) := put x i (!x i)

@[simp] theorem toggle_self (x : Word b) (i : Fin b) : toggle x i i = !x i := put_self _ _ _
theorem toggle_ne (x : Word b) {i j : Fin b} (h : j ≠ i) : toggle x i j = x j := by
  simp [toggle,put,h]

theorem toggle_phase (x : Word b) (i : Fin b) : ¬ (phase x ↔ phase (toggle x i)) :=
  phase_change x i _ (by simp)

variable {s : Finset (Fin b)} {x y z : Word b} {r t : ℕ} {A B C : Region b}

theorem packs_mono (h : Packs A r) (a : r ≤ t) : Packs A t := by
  obtain ⟨S,c,s⟩ := h
  exact ⟨S,c.trans a,s⟩

theorem packs_glue (a : Packs A r) (c : Packs B t)
    (eq : ∀ x, C x ↔ A x ∨ B x) (dis : ∀ x, A x → ¬ B x) :
    Packs C (r+t) := by
  classical
  obtain ⟨S,hs,bs,as,us⟩ := a
  obtain ⟨T,ht,bt,at',ut⟩ := c
  refine ⟨S ∪ T,(card_union_le _ _).trans (Nat.add_le_add hs ht),?_,?_,?_⟩
  · intro D hd
    exact (mem_union.mp hd).elim (bs D) (bt D)
  · intro x
    simp only [eq,as,at',mem_union]
    grind
  intro D hd E he x dx ex
  rcases mem_union.mp hd with hd|hd <;> rcases mem_union.mp he with he|he
  · exact us _ hd _ he x dx ex
  · exact (dis x ((as x).mpr ⟨_,hd,dx⟩) ((at' x).mpr ⟨_,he,ex⟩)).elim
  · exact (dis x ((as x).mpr ⟨_,he,ex⟩) ((at' x).mpr ⟨_,hd,dx⟩)).elim
  exact ut _ hd _ he x dx ex

theorem packs_single (h : Box A) : Packs A 1 := by
  classical
  exact ⟨{A},by simp,by simpa,by simp,by simp⟩

theorem face_box (s : Finset (Fin b)) (x : Word b) : Box (inFace s x) := by
  intro u v hu hv i j hj
  by_cases a : j = i
  · subst j
    exact (put_self _ _ _).trans (hv _ hj)
  simpa [put,a] using hu j hj

theorem edge_box (A : Region b) (i : Fin b) (z : Word b) :
    Box (inside A {i} z) := by
  intro u v hu hv j
  refine ⟨?_,face_box _ _ u v hu.2 hv.2 j⟩
  by_cases e : j = i
  · subst j
    have eq : put u i (v i) = v := by
      funext k
      by_cases a : k = i
      · simp [a]
      have h : k ∉ ({i} : Finset (Fin b)) := by simp [a]
      simpa [put,a] using (hu.2 k h).trans (hv.2 k h).symm
    rw [eq]
    exact hv.1
  have h : j ∉ ({i} : Finset (Fin b)) := by simp [e]
  have eq : put u j (v j) = u := by
    funext k
    by_cases a : k = j
    · subst k
      exact (put_self _ _ _).trans ((hv.2 j h).trans (hu.2 j h).symm)
    simp [put,a]
  rw [eq]
  exact hu.1

theorem face_split {i : Fin b} (_hi : i ∈ s) (hy : inFace s x y) (ne : x i ≠ y i)
    (a : Packs (inside A (s.erase i) x) r)
    (c : Packs (inside A (s.erase i) y) t) : Packs (inside A s x) (r+t) := by
  refine packs_glue a c (fun z => ?_) ?_
  · constructor
    · rintro ⟨az,hz⟩
      by_cases e : z i = x i
      · left
        refine ⟨az,fun j hj => ?_⟩
        by_cases h : j = i
        · exact h.symm ▸ e
        exact hz j fun m => hj (mem_erase.mpr ⟨h,m⟩)
      right
      refine ⟨az,fun j hj => ?_⟩
      by_cases h : j = i
      · subst j
        exact (Bool.eq_not_of_ne e).trans (Bool.eq_not_of_ne ne.symm).symm
      have no : j ∉ s := fun m => hj (mem_erase.mpr ⟨h,m⟩)
      exact (hz j no).trans (hy j no).symm
    rintro (⟨az,hz⟩|⟨az,hz⟩)
    · exact ⟨az,fun j hj => hz j (fun h => hj (mem_of_mem_erase h))⟩
    exact ⟨az,fun j hj => (hz j (fun h => hj (mem_of_mem_erase h))).trans (hy j hj)⟩
  intro z h k
  exact ne ((h.2 i (notMem_erase _ _)).symm.trans (k.2 i (notMem_erase _ _)))

theorem toggle_in {i : Fin b} (hi : i ∈ s) (x : Word b) : inFace s x (toggle x i) :=
  fun _ hj => toggle_ne _ (fun e => hj (e.symm ▸ hi))

theorem half_partition (A : Region b) (s : Finset (Fin b)) (hs : 0 < s.card) (x : Word b) :
    Packs (inside A s x) (2^(s.card-1)) := by
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    by_cases e : s.card = 1
    · obtain ⟨i,rfl⟩ := card_eq_one.mp e
      simpa using packs_single (edge_box A i x)
    obtain ⟨i,hi⟩ := card_pos.mp hs
    have cp : 0 < (s.erase i).card := by rw [card_erase_of_mem hi];omega
    have f (y) := ih _ (erase_ssubset hi) cp y
    have c := face_split hi (toggle_in hi x) (by simp) (f x) (f (toggle x i))
    rw [card_erase_of_mem hi,← Nat.mul_two,← pow_succ,
      show s.card-1-1+1 = s.card-1 by omega] at c
    exact c

theorem face_univ (A : Region b) (x : Word b) : inside A univ x = A := by
  funext y
  simp [inside,inFace]

theorem universal_partition (hb : 0 < b) (A : Region b) : Packs A (2^(b-1)) := by
  simpa [face_univ] using half_partition A univ (by simpa) (fun _ => false)

assert_kernel_only edge_box
assert_kernel_only packs_glue
assert_kernel_only half_partition
assert_kernel_only universal_partition

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.Paired
