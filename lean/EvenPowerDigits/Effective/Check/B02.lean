import EvenPowerDigits.Effective.Packed

namespace EvenPowerDigits.Effective

open Certificate

set_option maxHeartbeats 0 in
theorem block02 : allRows (verify v16 v17 16) 16 0 = true := by
  checkPackedBlock

end EvenPowerDigits.Effective
