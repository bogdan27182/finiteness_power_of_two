import EvenPowerDigits.Effective.PackedSound
import EvenPowerDigits.Effective.PackedTests
import EvenPowerDigits.Residues

namespace EvenPowerDigits.Effective

open Certificate Explicit

theorem packed_19 : ∀ i < 2^19, entry (counts 19) i = weights i := by
  refine packed_correct (t := 19) ?_
  intro j hj
  interval_cases j
  · exact level0
  · exact level1
  · exact level2
  · exact level3
  · exact level4
  · exact level5
  · exact level6
  · exact level7
  · exact level8
  · exact level9
  · exact level10
  · exact level11
  · exact level12
  · exact level13
  · exact level14
  · exact level15
  · exact level16
  · exact level17
  · exact level18

theorem weights_range {u : ℕ} (hu : u < 1048576) :
    (27494684:ℝ) ≤ weights (u%524288) ∧ (weights (u%524288) : ℝ) ≤ 47150286 := by
  obtain ⟨hl,hh,_⟩ := final_spec last_checked (u := u) hu
  exact_mod_cast And.intro hl hh

theorem actual_weights (u : ℤ) : (f 19 u:ℝ) = Certificate.weight weights u := by
  rw [counts_eq,Explicit.weight,packed_19 _ (res_lt _ _),res_succ]
  rfl

theorem extrema_19 :
    IsLeast (Set.range fun u : ℤ => (f 19 u : ℝ)) 27494684 ∧
    IsGreatest (Set.range fun u : ℤ => (f 19 u : ℝ)) 47150286 := by
  simp_rw [actual_weights]
  refine ⟨⟨⟨23965,?_⟩,?_⟩,⟨⟨12816,?_⟩,?_⟩⟩
  · change (weights 23965 : ℝ) = _
    rw [low_hit];norm_num
  · rintro _ ⟨u,rfl⟩
    exact (weights_range (residue_lt u)).1
  · change (weights 12816 : ℝ) = _
    rw [high_hit];norm_num
  rintro _ ⟨u,rfl⟩
  exact (weights_range (residue_lt u)).2

theorem word_bounds (j : ℕ) (u : ℤ) :
    (27494684/47150286:ℝ) * 2.499988^j ≤ (f j u : ℝ) ∧
      (f j u : ℝ) ≤ (47150286/27494684:ℝ) * 2.500012^j :=
  uniform_ratio (t := 19) (V := Certificate.weight weights)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun x => weights_range (residue_lt x))
    (fun _ hk x => (transfer_bounds Certificate.checked _ hk x).2.2) j u

theorem word_upper (j : ℕ) (u : ℤ) : (f j u : ℝ) ≤ 1.8 * 2.500012^j :=
  (word_bounds j u).2.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end EvenPowerDigits.Effective

namespace EvenPowerDigits

open Explicit Effective

theorem Explicit.imbalance19 : imbalanceCheck 19 677 29883391 = true :=
  checked_imbalance packed_19 last_checked

theorem imbalance_19 :
    IsGreatest (Set.range fun u : ℤ => |2 * (f 20 u : ℝ) / f 19 u - 5|) (677 / 29883391) := by
  obtain ⟨hu,he⟩ := imbalance (by decide) imbalance19
  exact ⟨by exact_mod_cast he, by rintro x ⟨u,rfl⟩; exact_mod_cast (hu u).2⟩

theorem ratio_constants :
    ∃ low high : ℝ, 0 < low ∧ 0 < high ∧
      IsLeast (Set.range (fun u : ℤ => (f 19 u : ℝ))) low ∧
      IsGreatest (Set.range (fun u : ℤ => (f 19 u : ℝ))) high ∧
      ∀ j u, low/high * 2.499988^j ≤ (f j u : ℝ) ∧ (f j u : ℝ) ≤ high/low * 2.500012^j :=
  ⟨27494684,47150286,by norm_num,by norm_num,extrema_19.1,extrema_19.2,Effective.word_bounds⟩

end EvenPowerDigits
