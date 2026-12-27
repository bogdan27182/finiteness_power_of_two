import EvenPowerDigits.Effective.Packed

namespace EvenPowerDigits.Effective

open Certificate

set_option maxHeartbeats 0 in
theorem block01 : allRows (verify v15 v16 15) 16 0 = true := by
  checkPackedBlock

end EvenPowerDigits.Effective
