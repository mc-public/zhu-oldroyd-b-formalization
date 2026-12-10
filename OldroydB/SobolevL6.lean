module

public import OldroydB.Fields
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The homogeneous Sobolev inequality for compactly supported functions on ℝ³

The `p = 2`, `p* = 6` Gagliardo–Nirenberg–Sobolev inequality controls the `L⁶` norm
by the `L²` norm of the first derivative, with a constant independent of the support.
The squared Euclidean dual norm is exactly the sum of squares of the Cartesian partials used in
Zhu's energy estimates. The inequality here is for compactly supported `C¹` functions;
no density argument extending it to general Sobolev classes is asserted.
-/

@[expose] public noncomputable section

namespace OldroydB

open MeasureTheory
open scoped BigOperators ENNReal NNReal

/-- Parseval for a scalar derivative in the Cartesian frame. -/
theorem norm_fderiv_sq_eq_sum_dx_sq (f : Scalar) (x : X) :
    ‖fderiv ℝ f x‖ ^ 2 = ∑ i : I3, (dx i f x) ^ 2 := by
  simpa only [dx, e, EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun I3 ℝ).norm_dual (fderiv ℝ f x)

private lemma eLpNorm_two_sq_eq_lintegral {E : Type*} [NormedAddCommGroup E] {g : X → E}
    (hg : AEStronglyMeasurable g volume) :
    eLpNorm g 2 volume ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 := by
  simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] using
    (eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hg)

/-- In `L²` the squared operator norm of the scalar derivative integrates to the exact sum
of the three squared component `L²` norms. This identity does not require compact support. -/
theorem eLpNorm_fderiv_two_sq_eq_sum_dx_two_sq (f : Scalar) (hf : ContDiff ℝ 1 f) :
    eLpNorm (fderiv ℝ f) 2 volume ^ 2 = ∑ i : I3, eLpNorm (dx i f) 2 volume ^ 2 := by
  have hc : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hdx (i : I3) : Continuous (dx i f) := hc.clm_apply (continuous_const (y := e i))
  have hen (x : X) : ‖fderiv ℝ f x‖ₑ ^ 2 = ∑ i : I3, ‖dx i f x‖ₑ ^ 2 := by
    have h : ‖fderiv ℝ f x‖ ^ 2 = ∑ i : I3, ‖dx i f x‖ ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using norm_fderiv_sq_eq_sum_dx_sq f x
    simpa only [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ sq_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using congrArg ENNReal.ofReal h
  rw [eLpNorm_two_sq_eq_lintegral hc.aestronglyMeasurable]
  simp_rw [hen, eLpNorm_two_sq_eq_lintegral (hdx _).aestronglyMeasurable]
  exact lintegral_finsetSum Finset.univ fun i _ ↦ (hdx i).eNorm.measurable.pow_const (2 : ℕ)

/-- The fixed constant from the sharp-exponent GNS estimate, specialized to real scalars on ℝ³.
It is independent of the function and its support; no claim of numerical optimality is made. -/
def sobolevL6Constant : ℝ≥0 := SNormLESNormFDerivOfEqConst ℝ (volume : Measure X) 2

/-- The homogeneous `L⁶` estimate for compactly supported `C¹` real scalars on ℝ³. -/
theorem eLpNorm_six_le_mul_eLpNorm_fderiv (f : Scalar) (hf : ContDiff ℝ 1 f)
    (hs : HasCompactSupport f) :
    eLpNorm f 6 volume ≤ (sobolevL6Constant : ℝ≥0∞) * eLpNorm (fderiv ℝ f) 2 volume := by
  have hdim : Module.finrank ℝ X = 3 := finrank_euclideanSpace_fin
  simpa only [sobolevL6Constant, ENNReal.coe_ofNat, NNReal.coe_ofNat] using
    (eLpNorm_le_eLpNorm_fderiv_of_eq (volume : Measure X) hf hs (p := 2) (p' := 6)
      (by norm_num) (by omega) (by norm_num [hdim]))

/-- A support-independent constant can be chosen before the compactly supported test function. -/
theorem exists_eLpNorm_six_le_mul_eLpNorm_fderiv :
    ∃ C : ℝ≥0, ∀ f : Scalar, ContDiff ℝ 1 f → HasCompactSupport f →
      eLpNorm f 6 volume ≤ (C : ℝ≥0∞) * eLpNorm (fderiv ℝ f) 2 volume :=
  ⟨sobolevL6Constant, eLpNorm_six_le_mul_eLpNorm_fderiv⟩

/-- The same homogeneous estimate in the squared, coordinate-summed convention of the energies. -/
theorem eLpNorm_six_sq_le_mul_sum_dx_two_sq (f : Scalar) (hf : ContDiff ℝ 1 f)
    (hs : HasCompactSupport f) :
    eLpNorm f 6 volume ^ 2 ≤ (sobolevL6Constant : ℝ≥0∞) ^ 2 *
      ∑ i : I3, eLpNorm (dx i f) 2 volume ^ 2 := by
  calc
    _ ≤ ((sobolevL6Constant : ℝ≥0∞) * eLpNorm (fderiv ℝ f) 2 volume) ^ 2 :=
      pow_le_pow_left' (eLpNorm_six_le_mul_eLpNorm_fderiv f hf hs) 2
    _ = _ := by rw [mul_pow, eLpNorm_fderiv_two_sq_eq_sum_dx_two_sq f hf]

end OldroydB
