module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith

/-! # Time weights used in the finite-interval energy estimates -/

public section

namespace OldroydB

open MeasureTheory Set

/-- No singularity of the shifted real power occurs on a finite interval starting at zero. -/
theorem intervalIntegrable_shifted_rpow {T : ℝ} (hT : 0 ≤ T) (q : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ (1 + s) ^ q) volume 0 T := by
  apply ContinuousOn.intervalIntegrable
  refine (continuousOn_const.add continuousOn_id).rpow_const ?_
  intro s hs
  rw [uIcc_of_le hT] at hs
  change 1 + s ≠ 0 ∨ 0 ≤ q
  exact Or.inl (ne_of_gt (by linarith only [hs.1]))

/-- The integrable tail `(1+s)^q`, for `q < -1`, has a bound independent of `T`. -/
theorem integral_shifted_rpow_le {q T : ℝ} (hT : 0 ≤ T) (hq : q < -1) :
    (∫ s in (0 : ℝ)..T, (1 + s) ^ q) ≤ -(q + 1)⁻¹ := by
  have h0 : (0 : ℝ) ∉ uIcc 1 (1 + T) := by
    rw [uIcc_of_le (show (1 : ℝ) ≤ 1 + T by linarith)]
    intro h
    linarith only [h.1]
  rw [intervalIntegral.integral_comp_add_left (fun s : ℝ ↦ s ^ q), add_zero,
    integral_rpow (Or.inr ⟨hq.ne, h0⟩), Real.one_rpow]
  have hnonneg := Real.rpow_nonneg (show 0 ≤ 1 + T by linarith) (q + 1)
  calc
    ((1 + T) ^ (q + 1) - 1) / (q + 1) ≤ -1 / (q + 1) :=
      div_le_div_of_nonpos_of_le (by linarith) (by linarith only [hnonneg])
    _ = -(q + 1)⁻¹ := by rw [neg_div, one_div]

/-- Uniform bound on the square of the inverse polynomial weight. -/
theorem integral_shifted_neg_two_le_one {T : ℝ} (hT : 0 ≤ T) :
    (∫ s in (0 : ℝ)..T, (1 + s) ^ (-2 : ℝ)) ≤ 1 := calc
  _ ≤ -((-2 : ℝ) + 1)⁻¹ := integral_shifted_rpow_le hT (by norm_num)
  _ = 1 := by norm_num

/-- Uniform bound on the weight used in the time Hölder estimate for `N₃` and `N₄`. -/
theorem integral_shifted_neg_three_halves_le_two {T : ℝ} (hT : 0 ≤ T) :
    (∫ s in (0 : ℝ)..T, (1 + s) ^ (-3 / 2 : ℝ)) ≤ 2 := calc
  _ ≤ -((-3 / 2 : ℝ) + 1)⁻¹ := integral_shifted_rpow_le hT (by norm_num)
  _ = 2 := by norm_num

end OldroydB
