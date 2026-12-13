import EvenPowerDigits.Effective.Packed

namespace EvenPowerDigits.Effective

open Certificate

set_option maxHeartbeats 0 in
theorem block20 : allRows last 16 4 = true := by
  checkPackedBlock

end EvenPowerDigits.Effective
