import EvenPowerDigits.Effective.Check.B00
import EvenPowerDigits.Effective.Check.B01
import EvenPowerDigits.Effective.Check.B02
import EvenPowerDigits.Effective.Check.B03
import EvenPowerDigits.Effective.Check.B04
import EvenPowerDigits.Effective.Check.B05
import EvenPowerDigits.Effective.Check.B06
import EvenPowerDigits.Effective.Check.B07
import EvenPowerDigits.Effective.Check.B08
import EvenPowerDigits.Effective.Check.B09
import EvenPowerDigits.Effective.Check.B10
import EvenPowerDigits.Effective.Check.B11
import EvenPowerDigits.Effective.Check.B12
import EvenPowerDigits.Effective.Check.B13
import EvenPowerDigits.Effective.Check.B14
import EvenPowerDigits.Effective.Check.B15
import EvenPowerDigits.Effective.Check.B16
import EvenPowerDigits.Effective.Check.B17
import EvenPowerDigits.Effective.Check.B18
import EvenPowerDigits.Effective.Check.B19
import EvenPowerDigits.Effective.Check.B20
import EvenPowerDigits.Effective.Check.B21
import EvenPowerDigits.Effective.Check.B22
import EvenPowerDigits.Effective.Check.B23
import EvenPowerDigits.Effective.Check.B24
import EvenPowerDigits.Effective.Check.B25
import EvenPowerDigits.Effective.Check.B26
import EvenPowerDigits.Effective.Check.B27
import EvenPowerDigits.Effective.Check.B28
import EvenPowerDigits.Effective.Check.B29
import EvenPowerDigits.Effective.Check.B30
import EvenPowerDigits.Effective.Check.B31

/-! The recurrence at all levels and every lift of every depth-19 class. -/

namespace EvenPowerDigits.Effective

open Certificate

theorem level0 : allRows (step 0) 1 0 = true :=
  early0

theorem level1 : allRows (step 1) 2 0 = true :=
  early1

theorem level2 : allRows (step 2) 3 0 = true :=
  early2

theorem level3 : allRows (step 3) 4 0 = true :=
  early3

theorem level4 : allRows (step 4) 5 0 = true :=
  early4

theorem level5 : allRows (step 5) 6 0 = true :=
  early5

theorem level6 : allRows (step 6) 7 0 = true :=
  early6

theorem level7 : allRows (step 7) 8 0 = true :=
  early7

theorem level8 : allRows (step 8) 9 0 = true :=
  early8

theorem level9 : allRows (step 9) 10 0 = true :=
  early9

theorem level10 : allRows (step 10) 11 0 = true :=
  early10

theorem level11 : allRows (step 11) 12 0 = true :=
  early11

theorem level12 : allRows (step 12) 13 0 = true :=
  early12

theorem level13 : allRows (step 13) 14 0 = true :=
  early13

theorem level14 : allRows (step 14) 15 0 = true :=
  early14

theorem level15 : allRows (step 15) 16 0 = true :=
  block01

theorem level16 : allRows (step 16) 17 0 = true :=
  (pair block02 block03)

theorem level17 : allRows (step 17) 18 0 = true :=
  (pair (pair block04 block05) (pair block06 block07))

theorem level18 : allRows (step 18) 19 0 = true :=
  (pair (pair (pair block08 block09) (pair block10 block11)) (pair (pair block12 block13) (pair block14 block15)))

theorem last_checked : allRows last 20 0 = true :=
  (pair (pair (pair (pair block16 block17) (pair block18 block19)) (pair (pair block20 block21) (pair block22 block23))) (pair (pair (pair block24 block25) (pair block26 block27)) (pair (pair block28 block29) (pair block30 block31))))

end EvenPowerDigits.Effective
