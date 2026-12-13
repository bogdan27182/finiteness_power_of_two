import EvenPowerDigits.Effective.Packed

namespace EvenPowerDigits.Effective

open Certificate

set_option maxHeartbeats 0 in
theorem block23 : allRows last 16 7 = true := by
  checkPackedBlock

end EvenPowerDigits.Effective
