import EvenPowerDigits.MomentTable

namespace EvenPowerDigits.Moment.Full

noncomputable def W : Nat → Nat := phiWeights 100 4 68
set_option maxHeartbeats 0 in
noncomputable def V : Nat → Nat := momentWeights 5 100 4 68 24

noncomputable def test := checkV W V 100 15625 3125 141

end EvenPowerDigits.Moment.Full
