import TetraStereo.Combinatorics.GeoPairRow127
import TetraStereo.Combinatorics.GeoPairRow183
import TetraStereo.Combinatorics.GeoPairRow194
import TetraStereo.Combinatorics.GeoPairRow276
import TetraStereo.Combinatorics.GeoPairRow366
import TetraStereo.Combinatorics.GeoPairRow399
import TetraStereo.Combinatorics.GeoPairRow527
import TetraStereo.Combinatorics.GeoPairRow665
import TetraStereo.Combinatorics.GeoPairRow725
import TetraStereo.Combinatorics.GeoPairRow841
import TetraStereo.Combinatorics.GeoPairRow858
import TetraStereo.Combinatorics.GeoPairRow947
import TetraStereo.Combinatorics.GeoPairRow1004
import TetraStereo.Combinatorics.GeoPairRow1008

namespace Zakharov.Pair
theorem checked {m l : ℕ} (hm : m ∈ masks) (hl : l ∈ masks) : Certified m l := by
  simp only [masks,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row127 l hl
  · exact row183 l hl
  · exact row194 l hl
  · exact row276 l hl
  · exact row366 l hl
  · exact row399 l hl
  · exact row527 l hl
  · exact row665 l hl
  · exact row725 l hl
  · exact row841 l hl
  · exact row858 l hl
  · exact row947 l hl
  · exact row1004 l hl
  · exact row1008 l hl

assert_kernel_only checked
end Zakharov.Pair
