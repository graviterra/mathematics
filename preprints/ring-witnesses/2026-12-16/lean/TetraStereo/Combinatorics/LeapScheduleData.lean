import TetraStereo.Combinatorics.LeapScheduleCheck

/-! # The sixty proposed reading counts, indexed by minimum distance -/
namespace TetraStereo.Combinatorics.Universal.Recover.Schedule

def cost (d : ℕ) : ℕ :=
  ([
    7,10,15,18,21,24,28,30,34,35,40,44,47,52,55,59,63,65,69,70,75,79,82,87,90,94,98,
    100,104,105,110,114,117,122,125,129,133,135,139,140,145,149,152,157,160,164,168,
    170,174,175,180,184,187,192,195,199,203,205,209,210] : List ℕ).getD (d-1) 0

end TetraStereo.Combinatorics.Universal.Recover.Schedule
