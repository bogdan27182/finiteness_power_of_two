import EvenPowerDigits.Effective.Packed

namespace EvenPowerDigits.Effective

open Certificate

set_option maxHeartbeats 0 in
theorem block21 : allRows last 16 5 = true := by
  checkPackedBlock

end EvenPowerDigits.Effective
