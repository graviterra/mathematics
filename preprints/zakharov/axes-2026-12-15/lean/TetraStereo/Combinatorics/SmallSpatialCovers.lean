import TetraStereo.Combinatorics.SmallSpatialChart
import TetraStereo.Combinatorics.SmallTwenty

/-!
# A spatial bound independent of the recurring family construction

The ticket lists from GeoCovers are private to that module. Replay them
here with the original checker, retaining the dependence on L(4).
-/
namespace Zakharov.Last
open Cover Ten
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

private def rows0 : List Ticket := [
  ⟨0,1,1,![1,0,0],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![1,1,3],![![],![],![]],[![]]⟩,
  ⟨1,1,1,![0,-1,0],![![1],![1],![1]],[![0],![1],![2],![3]]⟩,
  ⟨1,1,1,![0,0,0],![![0],![0],![1]],[![0],![1],![2],![3]]⟩,
  ⟨1,1,1,![0,1,3],![![1],![0],![-1]],[![0],![1],![2],![3]]⟩]

private theorem checked0 : Cover.check model0 rows0 1 = true := by
  decide +kernel

private def rows1 : List Ticket := [
  ⟨0,1,1,![0,0,1],![![],![],![]],[![]]⟩,
  ⟨0,2,1,![1,0,0],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![1,0,1],![![],![],![]],[![]]⟩,
  ⟨0,2,1,![1,1,2],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![2,1,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![3,1,1],![![],![],![]],[![]]⟩,
  ⟨1,1,1,![0,-1,0],![![0],![1],![1]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,0,0],![![0],![0],![1]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,0,0],![![1],![0],![0]],[![0],![1],![2]]⟩,
  ⟨1,1,2,![0,0,0],![![2],![1],![1]],[![0],![2],![4]]⟩,
  ⟨1,1,1,![0,1,2],![![1],![0],![0]],[![0],![1],![2]]⟩,
  ⟨1,1,2,![0,2,4],![![2],![0],![-1]],[![0],![2],![4]]⟩,
  ⟨2,2,-1,![0,1,0],![![0,1],![1,1],![2,1]],[![0,0],![-1,0],![0,-1],![1,-2],![0,-2],![1,-3],![2,-4],![1,-4]]⟩]

private theorem checked1 : Cover.check model1 rows1 3 = true := by
  decide +kernel

private def rows2 : List Ticket := [
  ⟨0,1,1,![0,1,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![2,1,2],![![],![],![]],[![]]⟩,
  ⟨1,1,1,![0,0,0],![![1],![1],![1]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,0,1],![![1],![0],![0]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,2,1],![![1],![0],![1]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,2,2],![![1],![-1],![0]],[![0],![1],![2]]⟩]

private theorem checked2 : Cover.check model2 rows2 1 = true := by
  decide +kernel

private def rows3 : List Ticket := [
  ⟨0,1,1,![1,0,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![1,0,2],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![1,1,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![2,1,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![2,2,1],![![],![],![]],[![]]⟩,
  ⟨2,1,1,![0,0,0],![![1,1],![0,1],![0,0]],[![0,0],![1,0],![0,1],![-1,2],![2,0],![1,1],![0,2],![-1,3],![-2,4],![1,2],![0,3],![-1,4],![0,4]]⟩]

private theorem checked3 : Cover.check model3 rows3 1 = true := by
  decide +kernel

private def rows4 : List Ticket := [
  ⟨0,1,1,![0,0,0],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![1,1,0],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![1,1,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![1,2,0],![![],![],![]],[![]]⟩,
  ⟨1,1,1,![1,0,0],![![1],![1],![2]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![2,0,0],![![0],![1],![1]],[![0],![1],![2]]⟩]

private theorem checked4 : Cover.check model4 rows4 1 = true := by
  decide +kernel

private def rows5 : List Ticket := [
  ⟨0,1,1,![1,1,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![2,1,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![2,2,1],![![],![],![]],[![]]⟩,
  ⟨1,1,1,![0,0,0],![![1],![1],![0]],[![0],![1],![2],![3]]⟩,
  ⟨1,1,1,![1,0,0],![![0],![0],![1]],[![0],![1],![2],![3]]⟩,
  ⟨1,1,1,![2,0,0],![![0],![1],![0]],[![0],![1],![2],![3]]⟩]

private theorem checked5 : Cover.check model5 rows5 1 = true := by
  decide +kernel

private def rows6 : List Ticket := [
  ⟨1,1,1,![0,0,0],![![1],![1],![1]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![1,0,0],![![0],![1],![0]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![1,0,1],![![1],![0],![2]],[![0],![1],![2]]⟩,
  ⟨1,1,2,![4,2,4],![![0],![2],![-1]],[![0],![2],![4]]⟩]

private theorem checked6 : Cover.check model6 rows6 1 = true := by
  decide +kernel

private def rows7 : List Ticket := [
  ⟨0,1,1,![0,1,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![1,0,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![1,1,0],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![1,1,1],![![],![],![]],[![]]⟩,
  ⟨1,1,1,![0,0,1],![![0],![1],![0]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,0,1],![![1],![0],![0]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,0,2],![![0],![1],![-1]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,0,2],![![1],![0],![-1]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,1,0],![![0],![0],![1]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,1,0],![![1],![0],![0]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,1,2],![![1],![0],![-1]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,2,0],![![1],![-1],![0]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,2,1],![![1],![-1],![0]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![1,0,0],![![0],![0],![1]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![1,0,0],![![0],![1],![0]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![1,0,2],![![0],![1],![-1]],[![0],![1],![2]]⟩,
  ⟨2,2,-1,![0,0,0],![![0,0],![0,1],![1,0]],[![0,0],![-1,0],![-2,0],![-3,0],![0,-1],![-1,-1],![-2,-1],![0,-2],![-1,-2],![0,-3]]⟩,
  ⟨2,2,-1,![0,0,0],![![0,1],![0,0],![1,0]],[![0,0],![-1,0],![-2,0],![-3,0],![0,-1],![-1,-1],![-2,-1],![0,-2],![-1,-2],![0,-3]]⟩,
  ⟨2,2,-1,![0,0,0],![![0,1],![1,0],![0,0]],[![0,0],![-1,0],![-2,0],![-3,0],![0,-1],![-1,-1],![-2,-1],![0,-2],![-1,-2],![0,-3]]⟩,
  ⟨2,2,-1,![0,0,-3],![![0,1],![1,0],![-1,-1]],[![0,0],![-1,0],![-2,0],![-3,0],![0,-1],![-1,-1],![-2,-1],![0,-2],![-1,-2],![0,-3]]⟩]

private theorem checked7 : Cover.check model7 rows7 6 = true := by
  decide +kernel

private def rows8 : List Ticket := [
  ⟨0,1,1,![1,1,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![2,1,0],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![2,1,1],![![],![],![]],[![]]⟩,
  ⟨1,1,1,![1,0,0],![![0],![1],![0]],[![0],![1],![2],![3]]⟩,
  ⟨2,1,1,![0,0,0],![![1,1],![0,0],![0,1]],[![0,0],![1,0],![0,1],![2,0],![1,1],![0,2],![-1,3],![3,0]]⟩]

private theorem checked8 : Cover.check model8 rows8 1 = true := by
  decide +kernel

private def rows9 : List Ticket := [
  ⟨0,2,1,![0,0,2],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![0,1,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![1,0,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![1,1,1],![![],![],![]],[![]]⟩,
  ⟨1,1,1,![0,0,1],![![0],![1],![0]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,0,1],![![1],![0],![0]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,2,1],![![1],![-1],![0]],[![0],![1],![2]]⟩,
  ⟨2,2,-1,![0,0,0],![![0,1],![1,0],![0,0]],[![0,0],![-1,0],![-2,0],![-3,0],![-4,0],![0,-1],![-1,-1],![-2,-1],![-3,-1],![0,-2],![-1,-2],![-2,-2],![0,-3],![-1,-3],![0,-4]]⟩]

private theorem checked9 : Cover.check model9 rows9 2 = true := by
  decide +kernel

private def rows10 : List Ticket := [
  ⟨0,1,1,![1,0,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![1,0,2],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![1,1,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![2,0,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![2,1,1],![![],![],![]],[![]]⟩,
  ⟨2,1,1,![0,0,0],![![1,1],![0,1],![0,0]],[![0,0],![1,0],![0,1],![-1,2],![2,0],![1,1],![0,2],![-1,3],![-2,4],![3,0],![2,1],![1,2],![4,0]]⟩]

private theorem checked10 : Cover.check model10 rows10 1 = true := by
  decide +kernel

private def rows11 : List Ticket := [
  ⟨0,1,1,![0,0,2],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![0,1,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![1,1,1],![![],![],![]],[![]]⟩,
  ⟨1,1,1,![0,0,1],![![1],![0],![0]],[![0],![1],![2],![3]]⟩,
  ⟨2,1,-1,![0,0,0],![![0,1],![1,0],![0,0]],[![0,0],![-1,0],![-2,0],![-3,0],![0,-1],![-1,-1],![-2,-1],![0,-2],![-1,-2],![-2,-2],![0,-3],![-1,-3],![0,-4],![-1,-4],![0,-5],![0,-6]]⟩]

private theorem checked11 : Cover.check model11 rows11 1 = true := by
  decide +kernel

variable {n : ℕ} {b : Fin 3 → Row (Fin n)}

theorem spatial_window (hg : Flats b) (hc : Covered (fun i l => b l i))
    (hd : 2 * L 4 < n) (hn : 42 < n) :
    (Fits (fun i l => b l i) model2 ∧ n ≤ 44) ∨
    (Fits (fun i l => b l i) model7 ∧ 3 * n ≤ 62 + 4 * L 4) ∨
    (Fits (fun i l => b l i) model9 ∧ 2 * n ≤ 47 + 2 * L 4) := by
  obtain ⟨P,hP,fit⟩ := hc
  simp only [models,List.mem_cons,List.not_mem_nil,or_false] at hP
  rcases hP with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have q := hg.covered checked0 fit
    simp [cost,rows0,Ticket.cost,Ticket.cap] at q
    omega
  · have q := hg.covered checked1 fit
    simp [cost,rows1,Ticket.cost,Ticket.cap] at q
    omega
  · have q := hg.covered checked2 fit
    simp [cost,rows2,Ticket.cost,Ticket.cap] at q
    exact Or.inl ⟨fit,by omega⟩
  · have q := hg.covered checked3 fit
    simp [cost,rows3,Ticket.cost,Ticket.cap] at q
    omega
  · have q := hg.covered checked4 fit
    simp [cost,rows4,Ticket.cost,Ticket.cap] at q
    omega
  · have q := hg.covered checked5 fit
    simp [cost,rows5,Ticket.cost,Ticket.cap] at q
    omega
  · have q := hg.covered checked6 fit
    simp [cost,rows6,Ticket.cost,Ticket.cap] at q
    omega
  · have q := hg.covered checked7 fit
    simp [cost,rows7,Ticket.cost,Ticket.cap] at q
    exact Or.inr (Or.inl ⟨fit,by omega⟩)
  · have q := hg.covered checked8 fit
    simp [cost,rows8,Ticket.cost,Ticket.cap] at q
    omega
  · have q := hg.covered checked9 fit
    simp [cost,rows9,Ticket.cost,Ticket.cap] at q
    exact Or.inr (Or.inr ⟨fit,by omega⟩)
  · have q := hg.covered checked10 fit
    simp [cost,rows10,Ticket.cost,Ticket.cap] at q
    omega
  · have q := hg.covered checked11 fit
    simp [cost,rows11,Ticket.cost,Ticket.cap] at q
    omega

theorem spatial_bound (hg : Flats b) (hc : Covered (fun i l => b l i))
    (hd : 2 * L 4 < n) (hn : 42 < n) :
    3 * n ≤ 62 + 4 * L 4 ∧ n ≤ 59 := by
  have lo := twenty
  rcases spatial_window hg hc hd hn with ⟨_,h⟩|⟨_,h⟩|⟨_,h⟩ <;> omega

assert_kernel_only spatial_window
assert_kernel_only spatial_bound
#print axioms Zakharov.Last.spatial_bound
end Zakharov.Last
