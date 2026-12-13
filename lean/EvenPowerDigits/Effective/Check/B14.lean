import EvenPowerDigits.Effective.Packed

namespace EvenPowerDigits.Effective

open Certificate

set_option maxHeartbeats 0 in
theorem block14 : allRows (verify v18 weights 18) 16 6 = true := by
  checkPackedBlock

end EvenPowerDigits.Effective
