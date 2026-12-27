import EvenPowerDigits.Effective.Packed

namespace EvenPowerDigits.Effective

open Certificate

set_option maxHeartbeats 0 in
theorem early0 : allRows (verify v0 v1 0) 1 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem early1 : allRows (verify v1 v2 1) 2 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem early2 : allRows (verify v2 v3 2) 3 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem early3 : allRows (verify v3 v4 3) 4 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem early4 : allRows (verify v4 v5 4) 5 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem early5 : allRows (verify v5 v6 5) 6 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem early6 : allRows (verify v6 v7 6) 7 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem early7 : allRows (verify v7 v8 7) 8 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem early8 : allRows (verify v8 v9 8) 9 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem early9 : allRows (verify v9 v10 9) 10 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem early10 : allRows (verify v10 v11 10) 11 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem early11 : allRows (verify v11 v12 11) 12 0 = true := by
  apply pair <;> decide +kernel

set_option maxHeartbeats 0 in
theorem early12 : allRows (verify v12 v13 12) 13 0 = true := by
  apply pair <;> apply pair <;> decide +kernel

set_option maxHeartbeats 0 in
theorem early13 : allRows (verify v13 v14 13) 14 0 = true := by
  apply pair <;> apply pair <;> apply pair <;> decide +kernel

set_option maxHeartbeats 0 in
theorem early14 : allRows (verify v14 v15 14) 15 0 = true := by
  apply pair <;> apply pair <;> apply pair <;> apply pair <;> decide +kernel

end EvenPowerDigits.Effective
