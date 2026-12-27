import EvenPowerDigits.Effective.Packed

namespace EvenPowerDigits.Effective

open Certificate

set_option maxHeartbeats 0 in
theorem block18 : allRows last 16 2 = true := by
  checkPackedBlock

end EvenPowerDigits.Effective
