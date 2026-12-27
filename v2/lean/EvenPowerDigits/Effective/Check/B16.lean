import EvenPowerDigits.Effective.Packed

namespace EvenPowerDigits.Effective

open Certificate

set_option maxHeartbeats 0 in
theorem block16 : allRows last 16 0 = true := by
  checkPackedBlock

end EvenPowerDigits.Effective
