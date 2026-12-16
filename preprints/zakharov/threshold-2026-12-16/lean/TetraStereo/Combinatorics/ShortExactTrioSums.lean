import TetraStereo.Combinatorics.ShortExactTrioGuard

/-!
# Exact supports of silent lists in a two-coordinate chart

On a fixed support the local detector of one list takes prime values
on the totals of every other silent list. A single pair of independent
directions on a larger set may serve all its subsets.
-/
namespace Zakharov.Transport.Trio
open Specialize.Triple Finset
variable {ι K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

def point (B : ι → Fin 2 → ZMod p) (X : ι → E K) (i : ι) : Fin 5 → K :=
  Fin.append (fun j => algebraMap (ZMod p) K (B i j)) (X i)

def Silent (B : ι → Fin 2 → ZMod p) (f : Fin p → ι) : Prop :=
  ∀ j, ∑ i, B (f i) j = 0

def total (X : ι → E K) (f : Fin p → ι) : E K := ∑ i, X (f i)

def On (B : ι → Fin 2 → ZMod p) (X : ι → E K) (S : Finset ι) (x : E K) :=
  ∀ f : Fin p → ι, (∀ i, f i ∈ S) → Silent B f →
    ∃ a : ZMod p, test x (total X f) = algebraMap (ZMod p) K a

variable {B : ι → Fin 2 → ZMod p} {X : ι → E K}

omit [Fact p.Prime] [Algebra (ZMod p) K] in
theorem test_sum (x : E K) (X : ι → E K) (f : Fin p → ι) :
    ∑ i, test x (X (f i)) = test x (total X f) := by
  simp only [test,total,sum_apply,mul_sum]
  exact sum_comm

theorem read (f : Fin p → ι) (hs : Silent B f)
    {x : E K} {c : K} {v : Fin 2 → K} {r : Fin p → ZMod p}
    (hr : ∀ i, algebraMap (ZMod p) K (r i) = c +
      (∑ j, v j * algebraMap (ZMod p) K (B (f i) j)) + test x (X (f i))) :
    test x (total X f) = algebraMap (ZMod p) K (∑ i, r i) := by
  have h := Ray.read_sum (x:=fun i => test x (X i)) (a:=1) (v:=v) (c:=c)
    (r:=r) hs (fun i => by simpa only [one_mul] using hr i)
  rwa [one_mul,test_sum,eq_comm] at h

theorem on_of_affine {x : E K} {c : K} {v : Fin 2 → K}
    {S : Finset ι} {r : ι → ZMod p} (hr : ∀ i ∈ S, algebraMap (ZMod p) K (r i) = c +
      (∑ j, v j * algebraMap (ZMod p) K (B i j)) + test x (X i)) : On B X S x := by
  intro f hf hs
  exact ⟨_,read (v:=v) (c:=c) (r:=r ∘ f) f hs (fun i => hr _ (hf i))⟩

variable [DecidableEq ι]

def Sums (B : ι → Fin 2 → ZMod p) (X : ι → E K) (S : Finset ι) (v : E K) :=
  ∃ f : Fin p → ι, univ.image f = S ∧ Silent B f ∧ (∃ i j, f i ≠ f j) ∧ total X f = v

theorem seen (h : Readout p (point B X)) (S : Finset ι) : Seen p (Sums B X S) := by
  rintro _ ⟨f,hf,hs,mix,rfl⟩
  obtain ⟨r,⟨c,u,hu⟩,ne⟩ := h f mix
  let x (j : Fin 3) := u (Fin.natAdd 2 j)
  let v (j : Fin 2) := u (Fin.castAdd 3 j)
  have hr (i) : algebraMap (ZMod p) K (r i) = c +
      (∑ j, v j * algebraMap (ZMod p) K (B (f i) j)) + test x (X (f i)) := by
    rw [hu,Fin.sum_univ_add (a:=2) (b:=3)]
    simp [x,v,point,test,add_assoc]
  refine ⟨x,?_,?_⟩
  · rintro _ ⟨g,hg,hz,_,rfl⟩
    have pre (i) : ∃ j, f j = g i := by
      obtain ⟨j,_,hj⟩ := mem_image.mp (show g i ∈ univ.image f by
        rw [hf,←hg]; exact mem_image_of_mem _ (mem_univ i))
      exact ⟨j,hj⟩
    choose k hk using pre
    exact ⟨_,read (v:=v) (c:=c) (r:=r ∘ k) g hz
      (fun i => by simpa only [Function.comp_apply,hk] using hr (k i))⟩
  · rw [read _ hs hr]
    exact (map_ne_zero_iff _ (algebraMap (ZMod p) K).injective).mpr ne

theorem On.reads {x : E K} {S T : Finset ι} (h : On B X T x) (sub : S ⊆ T) :
    Reads p (Sums B X S) x := by
  rintro _ ⟨f,hf,hs,_,rfl⟩
  exact h f (fun i => sub (hf ▸ mem_image_of_mem _ (mem_univ i))) hs

assert_kernel_only seen
assert_kernel_only on_of_affine
assert_kernel_only On.reads
end Zakharov.Transport.Trio
