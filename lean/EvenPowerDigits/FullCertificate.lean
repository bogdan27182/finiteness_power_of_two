import EvenPowerDigits.Full.B00
import EvenPowerDigits.Full.B01
import EvenPowerDigits.Full.B02
import EvenPowerDigits.Full.B03
import EvenPowerDigits.Full.B04
import EvenPowerDigits.Full.B05
import EvenPowerDigits.Full.B06
import EvenPowerDigits.Full.B07
import EvenPowerDigits.Full.B08
import EvenPowerDigits.Full.B09
import EvenPowerDigits.Full.B10
import EvenPowerDigits.Full.B11
import EvenPowerDigits.Full.B12
import EvenPowerDigits.Full.B13
import EvenPowerDigits.Full.B14
import EvenPowerDigits.Full.B15
import EvenPowerDigits.Full.B16
import EvenPowerDigits.Full.B17
import EvenPowerDigits.Full.B18
import EvenPowerDigits.Full.B19
import EvenPowerDigits.Full.B20
import EvenPowerDigits.Full.B21
import EvenPowerDigits.Full.B22
import EvenPowerDigits.Full.B23

namespace EvenPowerDigits.Moment.Full

/-- The first 24 blocks cover all valid indices. -/
theorem vector_checked : Certificate.allRows test 21 0 = true :=
  (pair
    (pair
      (pair
        (pair (pair block00 block01) (pair block02 block03))
        (pair (pair block04 block05) (pair block06 block07)))
      (pair
        (pair (pair block08 block09) (pair block10 block11))
        (pair (pair block12 block13) (pair block14 block15))))
    (pair
      (pair
        (pair (pair block16 block17) (pair block18 block19))
        (pair (pair block20 block21) (pair block22 block23)))
      (beyond (by decide))))

end EvenPowerDigits.Moment.Full
