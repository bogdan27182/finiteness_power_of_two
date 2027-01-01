module

public import EvenPowerDigits.Appendix.Logarithms

@[expose] public section


/-! Rational bounds for the logarithms in Sections 2–6.
The v2 recurrence evaluates the first 100 terms using natural numbers.
Each cross multiplication below reduces in the kernel. -/

namespace CountingV3
open Real EvenPowerDigits.Explicit EvenPowerDigits.Appendix.Logarithms
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem enclosure (a b p : ℕ) (hb : 0 < b) (ha : 10*a ≤ 7*b)
    (lo : p * denominator b 100 < 1000000000000 * numerator a b 100)
    (hi : 1000000000000 * numerator a b 100 < (p+1) * denominator b 100)
    {x : ℝ} (hx : 1 ≤ x) (he : (x-1)/(x+1) = (a:ℝ)/b) :
    (p:ℝ)/1000000000000 < log x ∧ log x < ((p:ℝ)+2)/1000000000000 := by
  let z := (a:ℝ)/b
  have hz : z ≤ 7/10 := by
    unfold z
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (show a*10 ≤ 7*b by omega)
  have hz' : 0 ≤ z := by unfold z; positivity
  have h₂ := pow_le_pow_left₀ hz' hz 2
  have h₃ := pow_le_pow_left₀ hz' hz 201
  have ht : 2*z^201/(201*(1-z^2)) < 1/1000000000000 := by
    rw [div_lt_iff₀ (by linarith : 0 < 201*(1-z^2))]
    linarith only [h₂,h₃]
  have h : 0 ≤ log x - S z 100 ∧ log x - S z 100 ≤ 2*z^201/(201*(1-z^2)) := by
    rw [show z = (x-1)/(x+1) from he.symm]
    exact appendix_log hx
  have hL := lower a hb (by decide : 0 < 1000000000000) lo
  have hU := upper a hb (by decide : 0 < 1000000000000) hi
  push_cast at hL hU
  change (p:ℝ)/1000000000000 < S z 100 at hL
  change S z 100 < ((p:ℝ)+1)/1000000000000 at hU
  constructor <;> linarith only [h.1,h.2,ht,hL,hU]

theorem logThree : 1.098612288668 < log 3 ∧ log 3 < 1.098612288670 := by
  convert enclosure 1 2 1098612288668 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (x := 3) (by norm_num) (by norm_num) using 1 <;> norm_num

theorem log117 : 0.157003748809 < log 1.17 ∧ log 1.17 < 0.157003748811 := by
  convert enclosure 17 217 157003748809 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (x := 1.17) (by norm_num) (by norm_num) using 1 <;> norm_num

theorem log5000000 : 1.609437912434 < log 5 ∧ log 5 < 1.609437912436 := by
  convert enclosure 4000000 6000000 1609437912434 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (x := 5) (by norm_num) (by norm_num) using 1 <;> norm_num

theorem log2500001 : 0.916291131874 < log 2.500001 ∧ log 2.500001 < 0.916291131876 := by
  convert enclosure 1500001 3500001 916291131874 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (x := 2.500001) (by norm_num) (by norm_num) using 1 <;> norm_num

theorem log3844760 : 1.346711182283 < log 3.84476 ∧ log 3.84476 < 1.346711182285 := by
  convert enclosure 2844760 4844760 1346711182283 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (x := 3.84476) (by norm_num) (by norm_num) using 1 <;> norm_num

theorem log3955410 : 1.375084262091 < log 3.95541 ∧ log 3.95541 < 1.375084262093 := by
  convert enclosure 2955410 4955410 1375084262091 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (x := 3.95541) (by norm_num) (by norm_num) using 1 <;> norm_num

theorem log4176430 : 1.429456814628 < log 4.17643 ∧ log 4.17643 < 1.429456814630 := by
  convert enclosure 3176430 5176430 1429456814628 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (x := 4.17643) (by norm_num) (by norm_num) using 1 <;> norm_num

theorem log3270450 : 1.184927590120 < log 3.27045 ∧ log 3.27045 < 1.184927590122 := by
  convert enclosure 2270450 4270450 1184927590120 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (x := 3.27045) (by norm_num) (by norm_num) using 1 <;> norm_num

theorem log4716300 : 1.551024593883 < log 4.7163 ∧ log 4.7163 < 1.551024593885 := by
  convert enclosure 3716300 5716300 1551024593883 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (x := 4.7163) (by norm_num) (by norm_num) using 1 <;> norm_num

theorem log4431000 : 1.488625292217 < log 4.431 ∧ log 4.431 < 1.488625292219 := by
  convert enclosure 3431000 5431000 1488625292217 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (x := 4.431) (by norm_num) (by norm_num) using 1 <;> norm_num

theorem log4452000 : 1.493353433413 < log 4.452 ∧ log 4.452 < 1.493353433415 := by
  convert enclosure 3452000 5452000 1493353433413 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (x := 4.452) (by norm_num) (by norm_num) using 1 <;> norm_num

theorem log4479000 : 1.499399807225 < log 4.479 ∧ log 4.479 < 1.499399807227 := by
  convert enclosure 3479000 5479000 1499399807225 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (x := 4.479) (by norm_num) (by norm_num) using 1 <;> norm_num

theorem log4552000 : 1.515566696824 < log 4.552 ∧ log 4.552 < 1.515566696826 := by
  convert enclosure 3552000 5552000 1515566696824 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (x := 4.552) (by norm_num) (by norm_num) using 1 <;> norm_num

theorem log4669600 : 1.541073414907 < log 4.6696 ∧ log 4.6696 < 1.541073414909 := by
  convert enclosure 3669600 5669600 1541073414907 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (x := 4.6696) (by norm_num) (by norm_num) using 1 <;> norm_num

theorem log5316000 : 1.670721140850 < log 5.316 ∧ log 5.316 < 1.670721140852 := by
  convert enclosure 4316000 6316000 1670721140850 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (x := 5.316) (by norm_num) (by norm_num) using 1 <;> norm_num

theorem log5270000 : 1.662030362553 < log 5.270 ∧ log 5.270 < 1.662030362555 := by
  convert enclosure 4270000 6270000 1662030362553 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (x := 5.270) (by norm_num) (by norm_num) using 1 <;> norm_num

theorem log5215000 : 1.651539088452 < log 5.215 ∧ log 5.215 < 1.651539088454 := by
  convert enclosure 4215000 6215000 1651539088452 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (x := 5.215) (by norm_num) (by norm_num) using 1 <;> norm_num

theorem log5114000 : 1.631981876868 < log 5.114 ∧ log 5.114 < 1.631981876870 := by
  convert enclosure 4114000 6114000 1631981876868 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (x := 5.114) (by norm_num) (by norm_num) using 1 <;> norm_num

theorem log5012230 : 1.611880925845 < log 5.01223 ∧ log 5.01223 < 1.611880925847 := by
  convert enclosure 4012230 6012230 1611880925845 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (x := 5.01223) (by norm_num) (by norm_num) using 1 <;> norm_num

theorem log2563650 : 0.941432024280 < log 2.56365 ∧ log 2.56365 < 0.941432024282 := by
  convert enclosure 1563650 3563650 941432024280 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (x := 2.56365) (by norm_num) (by norm_num) using 1 <;> norm_num

theorem log1761024 : 0.565895458041 < log 1.761024 ∧ log 1.761024 < 0.565895458043 := by
  convert enclosure 761024 2761024 565895458041 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (x := 1.761024) (by norm_num) (by norm_num) using 1 <;> norm_num

theorem log1808928 : 0.592734404626 < log 1.808928 ∧ log 1.808928 < 0.592734404628 := by
  convert enclosure 808928 2808928 592734404626 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (x := 1.808928) (by norm_num) (by norm_num) using 1 <;> norm_num

theorem log1826952 : 0.602649004472 < log 1.826952 ∧ log 1.826952 < 0.602649004474 := by
  convert enclosure 826952 2826952 602649004472 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (x := 1.826952) (by norm_num) (by norm_num) using 1 <;> norm_num

theorem log2671000 : 0.982452934127 < log 2.671 ∧ log 2.671 < 0.982452934129 := by
  convert enclosure 1671000 3671000 982452934127 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (x := 2.671) (by norm_num) (by norm_num) using 1 <;> norm_num

theorem log1711272 : 0.537236953637 < log 1.711272 ∧ log 1.711272 < 0.537236953639 := by
  convert enclosure 711272 2711272 537236953637 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (x := 1.711272) (by norm_num) (by norm_num) using 1 <;> norm_num

theorem log2840911 : 1.044124775383 < log 2.840911 ∧ log 2.840911 < 1.044124775385 := by
  convert enclosure 1840911 3840911 1044124775383 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (x := 2.840911) (by norm_num) (by norm_num) using 1 <;> norm_num

theorem log3952852 : 1.374437343694 < log 3.952852 ∧ log 3.952852 < 1.374437343696 := by
  convert enclosure 2952852 4952852 1374437343694 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (x := 3.952852) (by norm_num) (by norm_num) using 1 <;> norm_num

end
end CountingV3
