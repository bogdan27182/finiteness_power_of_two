import EvenPowerDigits.Effective.Packed

namespace EvenPowerDigits.Effective

open Certificate

set_option maxHeartbeats 0 in
theorem block30 : allRows last 16 14 = true := by
  checkPackedBlock

end EvenPowerDigits.Effective
