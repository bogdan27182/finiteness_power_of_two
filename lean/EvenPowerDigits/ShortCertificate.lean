import EvenPowerDigits.MomentTable

namespace EvenPowerDigits.Moment.Short

open Certificate

noncomputable def W : Nat → Nat := phiWeights 40 10 410
noncomputable def V : Nat → Nat := momentWeights 2 40 10 410 18

set_option maxHeartbeats 0 in
theorem weights_checked : allRows (checkW W 40 10 410) 9 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem vector_checked : allRows (checkV W V 40 125 25 154) 13 0 = true := by decide +kernel

end EvenPowerDigits.Moment.Short
