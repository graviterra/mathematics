import TetraStereo.Combinatorics.CubeOne
namespace Zakharov.Family.Cube19
open Ten Face ModelFilter

def weights : List (List ℤ) := [
  [0,1,2,1,1,2,2,2,2,1,1,2,1,1],
  [1,0,2,1,1,2,2,2,2,1,1,2,1,1],
  [1,1,1,1,1,2,2,2,2,1,1,2,1,1],
  [1,1,2,0,1,2,2,2,2,1,1,2,1,1],
  [1,1,2,1,0,2,2,2,2,1,1,2,1,1],
  [1,1,2,1,1,1,2,2,2,1,1,2,1,1],
  [1,1,2,1,1,2,1,2,2,1,1,2,1,1],
  [1,1,2,1,1,2,2,1,2,1,1,2,1,1],
  [1,1,2,1,1,2,2,2,1,1,1,2,1,1],
  [1,1,2,1,1,2,2,2,2,0,1,2,1,1],
  [1,1,2,1,1,2,2,2,2,1,0,2,1,1],
  [1,1,2,1,1,2,2,2,2,1,1,1,1,1],
  [1,1,2,1,1,2,2,2,2,1,1,2,0,1],
  [1,1,2,1,1,2,2,2,2,1,1,2,1,0]]

set_option maxHeartbeats 2400000
private def deletions : List ℤ → List (List ℤ)
  | [] => []
  | a::l => ((a-1)::l)::((deletions l).map (fun t => a::t))

private theorem fullSum {xs ys : List ℤ} (h : List.Forall₂ (· ≤ ·) xs ys) :
    xs.sum ≤ ys.sum ∧ (xs.sum = ys.sum → xs = ys) := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    simp only [List.sum_cons]
    exact ⟨add_le_add h ih.1, fun he => congrArg₂ List.cons (by omega) (ih.2 (by omega))⟩

private theorem deletion_list {xs ys : List ℤ} (h : List.Forall₂ (· ≤ ·) xs ys)
    (diff : xs.sum+1=ys.sum) : xs ∈ deletions ys := by
  induction h with
  | nil => simp at diff
  | @cons a b xs ys h h' ih =>
    have hh := fullSum h'
    simp only [List.sum_cons] at diff
    rw [deletions,List.mem_cons]
    by_cases e : a = b
    · right
      subst b
      exact List.mem_map.mpr ⟨xs,ih (by omega),rfl⟩
    · left
      rw [show a=b-1 by omega,hh.2 (by omega)]

private theorem deletion {a b c d e f g h i j k l m n : ℤ}
    (tot : a+b+c+d+e+f+g+h+i+j+k+l+m+n=19)
    (bound : a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 2 ∧ d ≤ 1 ∧ e ≤ 1 ∧ f ≤ 2 ∧ g ≤ 2 ∧ h ≤ 2 ∧ i ≤ 2 ∧ j ≤ 1 ∧ k ≤ 1 ∧ l ≤ 2 ∧ m ≤ 1 ∧ n ≤ 1) :
    [a,b,c,d,e,f,g,h,i,j,k,l,m,n] ∈ weights := by
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl,hm,hn⟩ := bound
  change [a,b,c,d,e,f,g,h,i,j,k,l,m,n] ∈ deletions [1,1,2,1,1,2,2,2,2,1,1,2,1,1]
  apply deletion_list
  · exact .cons ha (.cons hb (.cons hc (.cons hd (.cons he (.cons hf (.cons hg (.cons hh (.cons hi (.cons hj (.cons hk (.cons hl (.cons hm (.cons hn (.nil))))))))))))))
  · simp only [List.sum_cons,List.sum_nil]
    omega

theorem profiles {Y : Data} (mem : ∀ i, Y i ∈ model2) (h : CutRules Y) :
    (List.range 14).map (counts model2 Y) ∈ weights := by
  have tot := sum19 mem [(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),(1,13)] (by decide +kernel)
  have u0 := capacity mem h ⟨0,1,1,![0,1,1],![![],![],![]],[![]]⟩
    2 [(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have u1 := capacity mem h ⟨0,1,1,![1,0,1],![![],![],![]],[![]]⟩
    2 [(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have u2 := capacity mem h ⟨0,1,1,![1,1,1],![![],![],![]],[![]]⟩
    2 [(1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have u3 := capacity mem h ⟨0,1,1,![1,1,2],![![],![],![]],[![]]⟩
    2 [(1,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have u4 := capacity mem h ⟨0,1,1,![1,2,2],![![],![],![]],[![]]⟩
    2 [(1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have u5 := capacity mem h ⟨0,1,1,![2,1,2],![![],![],![]],[![]]⟩
    2 [(1,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have u6 := capacity mem h ⟨1,1,1,![0,0,0],![![0],![1],![1]],[![0],![1],![2]]⟩
    4 [(1,0),(1,2),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have u7 := capacity mem h ⟨1,1,1,![0,0,0],![![1],![0],![1]],[![0],![1],![2]]⟩
    4 [(1,0),(1,5),(1,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have u8 := capacity mem h ⟨1,1,1,![0,0,0],![![1],![1],![1]],[![0],![1],![2]]⟩
    4 [(1,0),(1,6),(1,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have u9 := capacity mem h ⟨1,1,1,![0,0,1],![![0],![1],![0]],[![0],![1],![2]]⟩
    4 [(1,1),(1,2),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have u10 := capacity mem h ⟨1,1,1,![0,0,1],![![1],![0],![0]],[![0],![1],![2]]⟩
    4 [(1,1),(1,5),(1,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have u11 := capacity mem h ⟨1,1,1,![0,0,1],![![1],![1],![1]],[![0],![1],![2]]⟩
    4 [(1,1),(1,7),(1,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have u12 := capacity mem h ⟨1,1,1,![0,2,1],![![1],![-1],![0]],[![0],![1],![2]]⟩
    4 [(1,3),(1,6),(1,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have u13 := capacity mem h ⟨1,1,1,![0,2,1],![![1],![0],![1]],[![0],![1],![2]]⟩
    4 [(1,3),(1,8),(1,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have u14 := capacity mem h ⟨1,1,1,![0,2,2],![![1],![-1],![0]],[![0],![1],![2]]⟩
    4 [(1,4),(1,7),(1,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have u15 := capacity mem h ⟨1,1,1,![0,2,2],![![1],![0],![0]],[![0],![1],![2]]⟩
    4 [(1,4),(1,8),(1,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have u16 := capacity mem h ⟨1,1,1,![2,0,1],![![0],![1],![1]],[![0],![1],![2]]⟩
    4 [(1,9),(1,11),(1,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have u17 := capacity mem h ⟨1,1,1,![2,0,2],![![0],![1],![0]],[![0],![1],![2]]⟩
    4 [(1,10),(1,11),(1,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [dot,one_mul,add_zero,← add_assoc] at *
  have wt := force tot u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17
  exact deletion tot wt

assert_kernel_only profiles
end Zakharov.Family.Cube19
