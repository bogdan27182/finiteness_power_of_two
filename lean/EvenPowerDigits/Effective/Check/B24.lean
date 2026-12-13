import EvenPowerDigits.Effective.Packed

namespace EvenPowerDigits.Effective

open Certificate

set_option maxHeartbeats 0 in
theorem block24 : allRows last 16 8 = true := by
  checkPackedBlock

end EvenPowerDigits.Effective
