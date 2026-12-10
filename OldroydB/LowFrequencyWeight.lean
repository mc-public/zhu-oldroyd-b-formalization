module

public import OldroydB.Energy
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Low-frequency and homogeneous embedding weights on `ℝ³`

In the Fourier convention of `Energy`, `r = 2π‖ξ‖`. The singular density `r⁻²` is
locally integrable because `2 < 3`; the dual weight `1 / (r² (1 + r²))` is integrable on all
of space. Real inverse powers are zero at the origin, in contrast to extended inverses: we
explicitly use nullity of that point before transferring to a genuinely singular `ℝ≥0∞` weight.
-/

@[expose] public noncomputable section

namespace OldroydB

open MeasureTheory Metric
open scoped ENNReal

/-- The square of the reciprocal `|D|` symbol is integrable on every ball around zero, including
when the radius is nonpositive (the ball is then empty). -/
theorem integrableOn_ball_inv_absDSymbol_sq (R : ℝ) :
    IntegrableOn (fun ξ : X ↦ (absDSymbol ξ ^ 2)⁻¹) (ball 0 R) volume := by
  refine integrableOn_ball_of_norm_le_rpow (α := 2) (C := ((2 * Real.pi) ^ 2)⁻¹)
    (by norm_num [X, I3]) (by norm_num [X, I3]) ?_ ?_
  · filter_upwards with ξ
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),
      Real.rpow_neg (norm_nonneg _), Real.rpow_two]
    simp [absDSymbol, mul_pow]
    exact (mul_comm _ _).le
  · apply Measurable.aestronglyMeasurable
    unfold absDSymbol
    fun_prop

/-- Integer-power spelling of the local result, as used by the homogeneous Sobolev symbols. -/
theorem integrableOn_ball_absDSymbol_zpow_neg_two (R : ℝ) :
    IntegrableOn (fun ξ : X ↦ absDSymbol ξ ^ (-2 : ℤ)) (ball 0 R) volume := by
  simpa only [zpow_neg, zpow_two, pow_two] using integrableOn_ball_inv_absDSymbol_sq R

/-- The actual extended-real inverse and the real inverse agree outside the null origin. -/
theorem ae_inv_absDSymbol_sq_eq_ofReal :
    ∀ᵐ ξ ∂(volume : Measure X), (ENNReal.ofReal (absDSymbol ξ) ^ 2)⁻¹ =
      ENNReal.ofReal ((absDSymbol ξ ^ 2)⁻¹) := by
  have h0 : ∀ᵐ ξ ∂(volume : Measure X), ξ ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [h0] with ξ hξ
  have hr : 0 < absDSymbol ξ := by
    unfold absDSymbol
    exact mul_pos (mul_pos (by norm_num) Real.pi_pos) (norm_pos_iff.mpr hξ)
  rw [ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hr), ENNReal.ofReal_pow hr.le]

/-- Even when the inverse is `∞` at `ξ = 0`, the low-frequency integral is finite. -/
theorem lintegral_ball_inv_absDSymbol_sq_lt_top (R : ℝ) :
    (∫⁻ ξ in ball (0 : X) R, (ENNReal.ofReal (absDSymbol ξ) ^ 2)⁻¹) < ∞ := by
  rw [lintegral_congr_ae (ae_restrict_of_ae ae_inv_absDSymbol_sq_eq_ofReal)]
  exact (lintegral_ofReal_le_lintegral_eNorm _).trans_lt
    (integrableOn_ball_inv_absDSymbol_sq R).hasFiniteIntegral

/-- A bounded Fourier amplitude has a controlled low-frequency negative moment. For finite `M`,
the right side is finite by `lintegral_ball_inv_absDSymbol_sq_lt_top`. -/
theorem low_frequency_moment_le_of_ae_bound (R : ℝ) (G : X → ℂ) {M : ℝ≥0∞}
    (hG : ∀ᵐ ξ ∂(volume.restrict (ball (0 : X) R)), ‖G ξ‖ₑ ≤ M) :
    (∫⁻ ξ in ball (0 : X) R, (ENNReal.ofReal (absDSymbol ξ) ^ 2)⁻¹ * ENNReal.ofReal (‖G ξ‖ ^ 2)) ≤
      (∫⁻ ξ in ball (0 : X) R, (ENNReal.ofReal (absDSymbol ξ) ^ 2)⁻¹) * M ^ 2 := by
  let w : X → ℝ≥0∞ := fun ξ ↦ (ENNReal.ofReal (absDSymbol ξ) ^ 2)⁻¹
  have hw : Measurable w := by unfold w absDSymbol; fun_prop
  calc _ ≤ ∫⁻ ξ in ball (0 : X) R, w ξ * M ^ 2 := by
           apply lintegral_mono_ae
           filter_upwards [hG] with ξ hξ
           change w ξ * ENNReal.ofReal (‖G ξ‖ ^ 2) ≤ w ξ * M ^ 2
           rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
           exact mul_le_mul' le_rfl (pow_le_pow_left' hξ 2)
    _ = _ := lintegral_mul_const (M ^ 2) hw

/-- Reciprocal of the squared `‖∇f‖_{H¹}` multiplier, with `r = 2π‖ξ‖`. -/
def inverseGradH1Weight (ξ : X) : ℝ := (absDSymbol ξ ^ 2)⁻¹ * (1 + absDSymbol ξ ^ 2)⁻¹

private theorem measurable_inverseGradH1Weight : Measurable inverseGradH1Weight := by
  unfold inverseGradH1Weight absDSymbol
  fun_prop

private theorem inverseGradH1Weight_nonneg (ξ : X) : 0 ≤ inverseGradH1Weight ξ := by
  unfold inverseGradH1Weight
  positivity

/-- On the unit ball the whole-space dual weight has just the `|D|⁻²` singularity. -/
theorem inverseGradH1Weight_le_inv_absDSymbol_sq (ξ : X) :
    inverseGradH1Weight ξ ≤ (absDSymbol ξ ^ 2)⁻¹ := by
  unfold inverseGradH1Weight
  exact mul_le_of_le_one_right (by positivity) ((inv_le_one₀ (by positivity)).mpr (by nlinarith))

/-- Outside the unit ball the weight has integrable `‖ξ‖⁻⁴` decay. -/
theorem inverseGradH1Weight_le_bessel_tail {ξ : X} (hξ : 1 ≤ ‖ξ‖) :
    inverseGradH1Weight ξ ≤ 2 * ((1 + ‖ξ‖ ^ 2) ^ 2)⁻¹ := by
  have hr : ‖ξ‖ ≤ absDSymbol ξ :=
    le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.two_le_pi] : 1 ≤ 2 * Real.pi)
  have h2 := pow_le_pow_left₀ (norm_nonneg ξ) hr 2
  have ha : 1 ≤ ‖ξ‖ ^ 2 := by nlinarith [sq_nonneg (‖ξ‖ - 1)]
  have hr2 : 0 < absDSymbol ξ ^ 2 := by linarith
  have hprod : ‖ξ‖ ^ 2 * (1 + ‖ξ‖ ^ 2) ≤ absDSymbol ξ ^ 2 * (1 + absDSymbol ξ ^ 2) := by
    gcongr
  have h : 1 / (absDSymbol ξ ^ 2 * (1 + absDSymbol ξ ^ 2)) ≤ 2 / (1 + ‖ξ‖ ^ 2) ^ 2 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 1 + ‖ξ‖ ^ 2 by positivity)]
  simpa only [inverseGradH1Weight, div_eq_mul_inv, one_mul, mul_inv] using h

/-- The inverse `∇H¹` weight is integrable globally. Neither the singularity at zero nor the
infinite-volume tail can be handled by boundedness alone. -/
theorem integrable_inverseGradH1Weight : Integrable inverseGradH1Weight (volume : Measure X) := by
  let B : Set X := ball 0 1
  have hnear : IntegrableOn inverseGradH1Weight B volume := by
    refine (integrableOn_ball_inv_absDSymbol_sq 1).mono'
      measurable_inverseGradH1Weight.aestronglyMeasurable.restrict ?_
    filter_upwards with ξ
    rw [Real.norm_eq_abs, abs_of_nonneg (inverseGradH1Weight_nonneg ξ)]
    exact inverseGradH1Weight_le_inv_absDSymbol_sq ξ
  have hdim : (Module.finrank ℝ X : ℝ) < 4 := by norm_num [X, I3]
  have htail : Integrable (fun ξ : X ↦ ((1 + ‖ξ‖ ^ 2) ^ 2)⁻¹) volume := by
    apply (integrable_rpow_neg_one_add_norm_sq (μ := volume) hdim).congr
    filter_upwards with ξ
    rw [show -(4 : ℝ) / 2 = -(2 : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_two]
  have hfar : IntegrableOn inverseGradH1Weight Bᶜ volume := by
    refine (htail.const_mul 2).integrableOn.mono'
      measurable_inverseGradH1Weight.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem (s := Bᶜ) measurableSet_ball.compl] with ξ hξ
    have hx : 1 ≤ ‖ξ‖ := le_of_not_gt fun h ↦ hξ (mem_ball_zero_iff.mpr h)
    rw [Real.norm_eq_abs, abs_of_nonneg (inverseGradH1Weight_nonneg ξ)]
    exact inverseGradH1Weight_le_bessel_tail hx
  simpa only [Set.union_compl_self, integrableOn_univ] using hnear.union hfar

/-- The nonnegative square root of the reciprocal gradient weight is the `L²` factor needed in
Fourier Cauchy–Schwarz; its norm is a universal spatial constant. -/
theorem memLp_sqrt_inverseGradH1Weight :
    MemLp (fun ξ : X ↦ Real.sqrt (inverseGradH1Weight ξ)) 2 volume := by
  apply (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.measurable.comp measurable_inverseGradH1Weight).aestronglyMeasurable).2
  apply integrable_inverseGradH1Weight.congr
  exact .of_forall fun ξ ↦ (Real.sq_sqrt (inverseGradH1Weight_nonneg ξ)).symm

/-- The true `ℝ≥0∞` reciprocal of the project's `‖∇f‖²_{H¹}` multiplier has finite integral,
although its value at the origin is infinite. -/
theorem lintegral_inv_sobolevWeight_one_one_lt_top :
    (∫⁻ ξ : X, (sobolevWeight 1 1 ξ)⁻¹) < ∞ := by
  have h0 : ∀ᵐ ξ ∂(volume : Measure X), ξ ≠ 0 := by rw [ae_iff]; simp
  have h : ∀ᵐ ξ ∂(volume : Measure X), (sobolevWeight 1 1 ξ)⁻¹ =
      ENNReal.ofReal (inverseGradH1Weight ξ) := by
    filter_upwards [h0] with ξ hξ
    have hr : 0 < absDSymbol ξ := by
      unfold absDSymbol
      exact mul_pos (mul_pos (by norm_num) Real.pi_pos) (norm_pos_iff.mpr hξ)
    rw [show sobolevWeight 1 1 ξ = ENNReal.ofReal (absDSymbol ξ ^ 2 * (1 + absDSymbol ξ ^ 2)) by
      simp [sobolevWeight, Finset.sum_range_succ]]
    rw [← ENNReal.ofReal_inv_of_pos (mul_pos (sq_pos_of_pos hr) (by positivity))]
    simp only [inverseGradH1Weight, mul_inv]
  rw [lintegral_congr_ae h]
  exact (lintegral_ofReal_le_lintegral_eNorm _).trans_lt
    integrable_inverseGradH1Weight.hasFiniteIntegral

end OldroydB
