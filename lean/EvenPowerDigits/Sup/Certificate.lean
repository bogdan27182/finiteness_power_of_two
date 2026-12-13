import EvenPowerDigits.Sup.B00
import EvenPowerDigits.Sup.B01
import EvenPowerDigits.Sup.B02
import EvenPowerDigits.Sup.B03
import EvenPowerDigits.Sup.B04
import EvenPowerDigits.Sup.B05
import EvenPowerDigits.Sup.B06
import EvenPowerDigits.Sup.B07
import EvenPowerDigits.Sup.B08
import EvenPowerDigits.Sup.B09
import EvenPowerDigits.Sup.B10
import EvenPowerDigits.Sup.B11

namespace EvenPowerDigits.Moment.Sup

theorem vector_checked : Certificate.allRows test 20 0 = true :=
  (pair
    (pair
      (pair (pair block00 block01) (pair block02 block03))
      (pair (pair block04 block05) (pair block06 block07)))
    (pair
      (pair (pair block08 block09) (pair block10 block11))
      (beyond (by decide))))

end EvenPowerDigits.Moment.Sup
