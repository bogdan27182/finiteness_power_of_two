import AppendixCore
import EvenPowerDigits.WeightTable

namespace EvenPowerDigits.Appendix

set_option maxHeartbeats 0

theorem grid_checked : Certificate.allRows grid 12 0 = true := by decide +kernel

theorem attain : B 2695 = 19826942867 ∧ B 135 = 20077820817702 := by decide +kernel

end EvenPowerDigits.Appendix
