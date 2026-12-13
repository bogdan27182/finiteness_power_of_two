import EvenPowerDigits.FullCheck

namespace EvenPowerDigits.Moment.Full

set_option maxHeartbeats 0 in
theorem block01 : Certificate.allRows test 16 1 = true := by checkMomentBlock

end EvenPowerDigits.Moment.Full
