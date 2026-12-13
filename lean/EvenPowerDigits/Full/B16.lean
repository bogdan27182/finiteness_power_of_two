import EvenPowerDigits.FullCheck

namespace EvenPowerDigits.Moment.Full

set_option maxHeartbeats 0 in
theorem block16 : Certificate.allRows test 16 16 = true := by checkMomentBlock

end EvenPowerDigits.Moment.Full
