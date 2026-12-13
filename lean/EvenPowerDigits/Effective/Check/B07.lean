import EvenPowerDigits.Effective.Packed

namespace EvenPowerDigits.Effective

open Certificate

set_option maxHeartbeats 0 in
theorem block07 : allRows (verify v17 v18 17) 16 3 = true := by
  checkPackedBlock

end EvenPowerDigits.Effective
