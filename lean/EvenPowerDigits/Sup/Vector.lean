import EvenPowerDigits.Sup.Table

namespace EvenPowerDigits.Moment.Sup

noncomputable def W : Nat → Nat := supWeights
set_option maxHeartbeats 0 in
noncomputable def V : Nat → Nat := supVector 20

noncomputable def test := check W V

end EvenPowerDigits.Moment.Sup
