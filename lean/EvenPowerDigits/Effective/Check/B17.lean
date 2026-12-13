import EvenPowerDigits.Effective.Packed

namespace EvenPowerDigits.Effective

open Certificate

set_option maxHeartbeats 0 in
theorem block17 : allRows last 16 1 = true := by
  checkPackedBlock

end EvenPowerDigits.Effective
