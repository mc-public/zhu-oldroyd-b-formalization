module

public import OldroydB.EnergyInterpolationWeights
public import OldroydB.EnergyInterpolationSpatial
public import OldroydB.ProjectedSpectrumBound
import Mathlib.Tactic.Ring

/-!
# Stress-supremum spatial geometric interpolation for Zhu §3

This module proves the stress-level frequency interpolation behind the `E₁ ≤ C √E₀ √E₂`
estimate of Zhu (JFA 2018):

`pDivSobolevSq 2 (-1) τ ≤ 2 (tensorSobolevSq 3 (-1) τ) ^ (1/2) (pDivSobolevSq 1 0 τ) ^ (1/2)`.

The pointwise input combines two facts.  The projected divergence spectrum contracts the
tensor spectrum frequencywise (`pDivSpectrum_sum_norm_sq_le`: no hypothesis `ξ ≠ 0`, valid
also at the null frequency), and the fourth weight inequality of
`OldroydB.EnergyInterpolationWeights` relates the stress-supremum weight to the tensor
level and pDiv dissipation weights away from `ξ = 0`.  Multiplying the first bound by one
common pDiv density turns the two into the squared geometric bound

`(W(2,-1) ρ)² ≤ 2 (W(3,-1) ρ_τ) (W(1,0) ρ)`

almost everywhere, and `lintegral_geometric_of_sq_le` upgrades it to the spectral
integrals.  The point `ξ = 0` is Lebesgue-null; the real spectrum norms themselves are kept
throughout, and no `∞.toReal` conversion is used.

The measurability of the pDiv and tensor spectral densities is not available from the
definitions in `OldroydB.Energy` alone, so the two corresponding `AEMeasurable` hypotheses
are explicit; a later instantiation is expected to discharge them.
-/

@[expose] public noncomputable section

namespace OldroydB

open MeasureTheory
open scoped BigOperators ENNReal

/-- Spectral density of the projected divergence, summed over the three components. -/
def pDivDensity (τ : Tensor) (ξ : X) : ℝ≥0∞ :=
  ∑ i : I3, ENNReal.ofReal (‖pDivSpectrum τ ξ i‖ ^ 2)

/-- Spectral density of the tensor spectrum, with the two matrix indices encoded as `I3 × I3`
so that it aligns definitionally with `tensorSobolevSq`. -/
def tensorDensity (τ : Tensor) (ξ : X) : ℝ≥0∞ :=
  ∑ ij : I3 × I3, ENNReal.ofReal (‖tensorSpectrum τ ξ ij.1 ij.2‖ ^ 2)

/-- The tensor density as a double sum over the two matrix indices. -/
lemma tensorDensity_eq_sum (τ : Tensor) (ξ : X) :
    tensorDensity τ ξ =
      ∑ i : I3, ∑ j : I3, ENNReal.ofReal (‖tensorSpectrum τ ξ i j‖ ^ 2) := by
  unfold tensorDensity
  rw [Fintype.sum_prod_type]

/-- The projected-divergence density is controlled by the tensor density through the
frequencywise contraction of `pDivSpectrum_sum_norm_sq_le`. -/
lemma pDivDensity_le_absDSymbol_sq_mul_tensorDensity (τ : Tensor) (ξ : X) :
    pDivDensity τ ξ ≤ ENNReal.ofReal (absDSymbol ξ ^ 2) * tensorDensity τ ξ := by
  have h := ENNReal.ofReal_le_ofReal (pDivSpectrum_sum_norm_sq_le τ ξ)
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg (‖pDivSpectrum τ ξ i‖))] at h
  rw [ENNReal.ofReal_mul (sq_nonneg (absDSymbol ξ))] at h
  have hτ : ENNReal.ofReal (∑ i : I3, ∑ j : I3, ‖tensorSpectrum τ ξ i j‖ ^ 2) =
      tensorDensity τ ξ := by
    rw [tensorDensity, Fintype.sum_prod_type]
    rw [ENNReal.ofReal_sum_of_nonneg
      (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (‖tensorSpectrum τ ξ i j‖))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => sq_nonneg (‖tensorSpectrum τ ξ i j‖)]
  rw [hτ] at h
  exact h

/-- Almost-everywhere squared geometric bound for the density-weighted stress weights. -/
lemma ae_pDivDensity_sq_le (τ : Tensor) : ∀ᵐ ξ ∂(volume : Measure X),
    (sobolevWeight 2 (-1) ξ * pDivDensity τ ξ) ^ 2 ≤
      2 * (sobolevWeight 3 (-1) ξ * tensorDensity τ ξ) *
        (sobolevWeight 1 0 ξ * pDivDensity τ ξ) := by
  filter_upwards [ae_ne_zero_volume] with ξ hξ
  have hρ : pDivDensity τ ξ ≤ ENNReal.ofReal (absDSymbol ξ ^ 2) * tensorDensity τ ξ :=
    pDivDensity_le_absDSymbol_sq_mul_tensorDensity τ ξ
  have hw : ENNReal.ofReal (absDSymbol ξ ^ 2) * sobolevWeight 2 (-1) ξ ^ 2 ≤
      2 * sobolevWeight 3 (-1) ξ * sobolevWeight 1 0 ξ :=
    absDSymbol_sq_mul_sobolevWeight_two_neg_one_sq_le ξ hξ
  calc (sobolevWeight 2 (-1) ξ * pDivDensity τ ξ) ^ 2
      = sobolevWeight 2 (-1) ξ ^ 2 * (pDivDensity τ ξ * pDivDensity τ ξ) := by ring
    _ ≤ sobolevWeight 2 (-1) ξ ^ 2 *
          ((ENNReal.ofReal (absDSymbol ξ ^ 2) * tensorDensity τ ξ) * pDivDensity τ ξ) := by
        gcongr
    _ = (ENNReal.ofReal (absDSymbol ξ ^ 2) * sobolevWeight 2 (-1) ξ ^ 2) *
          (tensorDensity τ ξ * pDivDensity τ ξ) := by ring
    _ ≤ (2 * sobolevWeight 3 (-1) ξ * sobolevWeight 1 0 ξ) *
          (tensorDensity τ ξ * pDivDensity τ ξ) := by gcongr
    _ = 2 * (sobolevWeight 3 (-1) ξ * tensorDensity τ ξ) *
          (sobolevWeight 1 0 ξ * pDivDensity τ ξ) := by ring

/-- Stress-supremum interpolation: `pDivSobolevSq 2 (-1)` is bounded by the geometric mean of
`tensorSobolevSq 3 (-1)` and `pDivSobolevSq 1 0`.  The spectral density measurability is
explicit because it is not supplied by the definitions of `OldroydB.Energy`. -/
theorem pDivSobolevSq_two_neg_one_geometric {τ : Tensor}
    (hdt : AEMeasurable (tensorDensity τ) volume)
    (hdw : AEMeasurable (pDivDensity τ) volume) :
    pDivSobolevSq 2 (-1) τ ≤ 2 * (tensorSobolevSq 3 (-1) τ) ^ (1 / 2 : ℝ) *
      (pDivSobolevSq 1 0 τ) ^ (1 / 2 : ℝ) := by
  by_cases h : StressL2 τ
  · rw [pDivSobolevSq, ite_eq_left h, tensorSobolevSq, ite_eq_left h, pDivSobolevSq,
      ite_eq_left h]
    exact lintegral_geometric_of_sq_le (ae_pDivDensity_sq_le τ)
      ((measurable_sobolevWeight 3 (-1)).aemeasurable.mul hdt)
      ((measurable_sobolevWeight 1 0).aemeasurable.mul hdw)
  · simp [pDivSobolevSq, tensorSobolevSq, h]

end OldroydB
