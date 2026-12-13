import EvenPowerDigits.Sup.Check

namespace EvenPowerDigits.Moment.Sup

set_option maxHeartbeats 0 in
theorem block01 : Certificate.allRows test 16 1 = true := by checkSupBlock

end EvenPowerDigits.Moment.Sup
