import EvenPowerDigits.Effective.Packed

namespace EvenPowerDigits.Effective

open Certificate

set_option maxHeartbeats 0 in
theorem block03 : allRows (verify v16 v17 16) 16 1 = true := by
  checkPackedBlock

end EvenPowerDigits.Effective
