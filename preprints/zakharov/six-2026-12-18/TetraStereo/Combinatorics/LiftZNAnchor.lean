import TetraStereo.Combinatorics.LiftZNDecode
import TetraStereo.Combinatorics.LiftZBuckets

/-!
A center absent from the support is the midpoint of two occupied sites.
An independent integer affine expression using the two neighboring centers
ensures that the midpoint reading remains an integer.
-/
namespace Zakharov.Family.LiftZ.Nineteen
open Eight Ten Face
variable {Y : Record} {a b c d : I}

abbrev Scalar := Row (Fin 19)
def AnchorValue (Y : Record) (a : I) (f : Scalar → ℤ) :=
  (∀ (r : Scalar) (m w : ℤ) (v : Fin 3 → ℤ),
    (∀ i, m * r i = w + ∑ j, v j * Y i j) → m * f r = w + ∑ j, v j * ptO a j) ∧
  (∀ r : Scalar, Generated Y (fun _ => True) r →
    (∀ i, 0 ≤ r i ∧ r i ≤ 3) → 0 ≤ f r ∧ f r ≤ 3) ∧
  (∀ r s t : Scalar, (∀ i, r i + s i + t i = 3) → f r + f s + f t = 3)

private theorem occupied {p : Point} (h : 0 < wt Y p) : ∃ i, Y i = p := by
  by_contra! miss
  simp [wt,Eight.hit,miss] at h

private theorem idents (hd : Distinct a b c d) :
    (∀ j, ptO a j = ptX c b j + ptO c j - ptO d j) ∧
    (∀ j, 2 * ptO a j = ptX c b j + ptX d b j) := by
  have test : ∀ a b c d : I, a≠b → a≠c → a≠d → b≠c → b≠d → c≠d →
      (∀ j, ptO a j = ptX c b j + ptO c j - ptO d j) ∧
      (∀ j, 2 * ptO a j = ptX c b j + ptX d b j) := by decide +kernel
  obtain ⟨u,v,w,x,y,z⟩ := hd
  exact test a b c d u v w x y z

set_option maxHeartbeats 2500000 in
theorem anchor (reach : Reach Y a) : ∃ f, AnchorValue Y a f := by
  rcases reach with haveA|⟨b,c,d,hd,haveC,haveD,px,py⟩
  · obtain ⟨i,hi⟩ := occupied haveA
    refine ⟨fun r => r i,fun r m w v e => ?_,fun r _ rg => rg i,fun r s t tot => tot i⟩
    simpa only [hi] using e i
  obtain ⟨i,hi⟩ := occupied haveC
  obtain ⟨j,hj⟩ := occupied haveD
  obtain ⟨k,hk⟩ := occupied px
  obtain ⟨l,hl⟩ := occupied py
  obtain ⟨e1,e2⟩ := idents hd
  let f : Scalar → ℤ := fun r => r k + r i - r j
  have affine (r : Scalar) (m w : ℤ) (v : Fin 3 → ℤ)
      (h : ∀ i, m * r i = w + ∑ j, v j * Y i j) :
      m * f r = w + ∑ j, v j * ptO a j := by
    simp only [f,mul_sub,mul_add,h,hi,hj,hk,Fin.sum_univ_three,e1]
    ring
  refine ⟨f,affine,?_,?_⟩
  · rintro r ⟨m,w,hm,v,hv⟩ rg
    have atA := affine r m w v fun i => hv i trivial
    have atK := hv k trivial
    have atL := hv l trivial
    have twice : 2*f r = r k + r l := by
      apply mul_left_cancel₀ hm
      simp only [hk,hl,Fin.sum_univ_three] at atA atK atL
      linear_combination 2 * atA - atK - atL + v 0 * e2 0 + v 1 * e2 1 + v 2 * e2 2
    have := rg k
    have := rg l
    omega
  · intro r s t tot
    unfold f
    linear_combination tot k + tot i - tot j

def readQ (f g h k : Scalar → ℤ) (r : Scalar) : Q := (f r,g r,h r,k r)

set_option maxHeartbeats 1100000 in
theorem fit19 {f g h k : Scalar → ℤ} (hd : Distinct a b c d)
    (he : AnchorValue Y a f) (hf : AnchorValue Y b g)
    (hg : AnchorValue Y c h) (hl : AnchorValue Y d k)
    {r : Scalar} (gen : Generated Y (fun _ => True) r) :
    Matches Y (atoms a b c d) (readQ f g h k r) r := by
  obtain ⟨m,w,hm,v,hv⟩ := gen
  intro p hp i hi
  have cert := coordinates hd hp
  unfold correct at cert
  obtain ⟨h0,h1⟩ := of_decide_eq_true cert
  have t := hv i trivial
  have t0 := he.1 r m w v fun i => hv i trivial
  have t1 := hf.1 r m w v fun i => hv i trivial
  have t2 := hg.1 r m w v fun i => hv i trivial
  have t3 := hl.1 r m w v fun i => hv i trivial
  simp only [hi,Fin.sum_univ_three] at t t0 t1 t2 t3
  apply mul_left_cancel₀ hm
  have z := h1 0
  have y := h1 1
  have x := h1 2
  simp only [dot,readQ,mul_one] at h0 z y x ⊢
  linear_combination t - p.2.1 * t0 - p.2.2.1 * t1 - p.2.2.2.1 * t2 - p.2.2.2.2 * t3
    - w * h0 - v 0 * z - v 1 * y - v 2 * x

assert_kernel_only anchor
assert_kernel_only fit19
end Zakharov.Family.LiftZ.Nineteen
