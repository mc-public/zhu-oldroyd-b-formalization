module

public import OldroydB.SpectralMeasurable
import Mathlib.Tactic.FunProp

/-!
# The triangle inequality for the tensor Sobolev norms

For `A, B : Tensor` we prove

`tensorSobolevSq k d (A + B) ≤ 2 (tensorSobolevSq k d A + tensorSobolevSq k d B)`

from the a.e. additivity of the Plancherel representatives (`fourierCoord_add`), the
pointwise estimate `‖z + w‖² ≤ 2 (‖z‖² + ‖w‖²)` for complex numbers, and the measurability
of the weighted spectral densities. If either `StressL2` domain condition fails, the
right-hand side is `∞`, so no extra hypothesis is needed. The square-root (small-data norm)
version with the same constant `2` is also recorded; it is the form consumed by the Hookean
initial-data estimate.
-/

@[expose] public noncomputable section

namespace OldroydB

open MeasureTheory
open scoped BigOperators ENNReal

/-! ## Measurability of the weighted tensor density -/

/-- Each `sobolevWeight` is a measurable function of the frequency. -/
private lemma measurable_sobolevWeight (k : ℕ) (d : ℤ) :
    Measurable (fun ξ : X => sobolevWeight k d ξ) := by
  unfold sobolevWeight absDSymbol
  fun_prop

/-- The `L²` domain of tensors is closed under pointwise addition. -/
private lemma stressL2_add {τ σ : Tensor} (hτ : StressL2 τ) (hσ : StressL2 σ) :
    StressL2 (τ + σ) := fun i j => scalarL2_add (hτ i j) (hσ i j)

/-! ## The pointwise and a.e. estimates -/

/-- The elementary scalar estimate `‖z + w‖² ≤ 2 (‖z‖² + ‖w‖²)` for `z w : ℂ`. -/
private lemma norm_add_sq_le_two_mul_complex (z w : ℂ) :
    ‖z + w‖ ^ 2 ≤ 2 * (‖z‖ ^ 2 + ‖w‖ ^ 2) := by
  have h1 : ‖z + w‖ ≤ ‖z‖ + ‖w‖ := norm_add_le z w
  have h2 : ‖z + w‖ ^ 2 ≤ (‖z‖ + ‖w‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : (‖z‖ + ‖w‖) ^ 2 ≤ 2 * (‖z‖ ^ 2 + ‖w‖ ^ 2) := by
    nlinarith [sq_nonneg (‖z‖ - ‖w‖)]
  exact h2.trans h3

/-- Componentwise additivity of the tensor spectrum, with one common null set. -/
private lemma tensorSpectrum_add {τ σ : Tensor} (hτ : StressL2 τ) (hσ : StressL2 σ) :
    ∀ᵐ ξ ∂(volume : Measure X), ∀ p : I3 × I3,
      tensorSpectrum (τ + σ) ξ p.1 p.2 =
        tensorSpectrum τ ξ p.1 p.2 + tensorSpectrum σ ξ p.1 p.2 := by
  have h (p : I3 × I3) : ∀ᵐ ξ ∂(volume : Measure X),
      tensorSpectrum (τ + σ) ξ p.1 p.2 =
        tensorSpectrum τ ξ p.1 p.2 + tensorSpectrum σ ξ p.1 p.2 := by
    have hfun : (fun x => (τ + σ) x p.1 p.2) =
        (fun x => τ x p.1 p.2) + (fun x => σ x p.1 p.2) := by
      funext x
      simp only [Pi.add_apply, Matrix.add_apply]
    simp only [tensorSpectrum]
    rw [hfun]
    exact fourierCoord_add (hτ p.1 p.2) (hσ p.1 p.2)
  filter_upwards [Filter.eventually_all.mpr h] with ξ hξ
  exact hξ

/-- The squared tensor density of `A + B` is controlled by twice the sum of the densities
of `A` and `B`, almost everywhere. -/
private lemma tensorDensity_add_le {τ σ : Tensor} (hτ : StressL2 τ) (hσ : StressL2 σ) :
    ∀ᵐ ξ ∂(volume : Measure X),
      (∑ p : I3 × I3, ENNReal.ofReal (‖tensorSpectrum (τ + σ) ξ p.1 p.2‖ ^ 2)) ≤
        2 * ((∑ p : I3 × I3, ENNReal.ofReal (‖tensorSpectrum τ ξ p.1 p.2‖ ^ 2)) +
          (∑ p : I3 × I3, ENNReal.ofReal (‖tensorSpectrum σ ξ p.1 p.2‖ ^ 2))) := by
  filter_upwards [tensorSpectrum_add hτ hσ] with ξ hξ
  calc
    (∑ p : I3 × I3, ENNReal.ofReal (‖tensorSpectrum (τ + σ) ξ p.1 p.2‖ ^ 2))
        = ∑ p : I3 × I3, ENNReal.ofReal
            (‖tensorSpectrum τ ξ p.1 p.2 + tensorSpectrum σ ξ p.1 p.2‖ ^ 2) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [hξ p]
    _ ≤ ∑ p : I3 × I3, 2 * (ENNReal.ofReal (‖tensorSpectrum τ ξ p.1 p.2‖ ^ 2) +
          ENNReal.ofReal (‖tensorSpectrum σ ξ p.1 p.2‖ ^ 2)) := by
          refine Finset.sum_le_sum fun p _ => ?_
          have h := norm_add_sq_le_two_mul_complex
            (tensorSpectrum τ ξ p.1 p.2) (tensorSpectrum σ ξ p.1 p.2)
          calc ENNReal.ofReal
                (‖tensorSpectrum τ ξ p.1 p.2 + tensorSpectrum σ ξ p.1 p.2‖ ^ 2)
              ≤ ENNReal.ofReal
                  (2 * (‖tensorSpectrum τ ξ p.1 p.2‖ ^ 2 +
                    ‖tensorSpectrum σ ξ p.1 p.2‖ ^ 2)) :=
                ENNReal.ofReal_le_ofReal h
            _ = 2 * (ENNReal.ofReal (‖tensorSpectrum τ ξ p.1 p.2‖ ^ 2) +
                  ENNReal.ofReal (‖tensorSpectrum σ ξ p.1 p.2‖ ^ 2)) := by
                rw [ENNReal.ofReal_mul (by norm_num),
                  ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_ofNat]
    _ = 2 * ((∑ p : I3 × I3, ENNReal.ofReal (‖tensorSpectrum τ ξ p.1 p.2‖ ^ 2)) +
          (∑ p : I3 × I3, ENNReal.ofReal (‖tensorSpectrum σ ξ p.1 p.2‖ ^ 2))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]

/-- The weighted spectral integrals satisfy the triangle inequality when both spectra are
in the `L²` domain. -/
private lemma spectrumIntegral_add_le (k : ℕ) (d : ℤ) (τ σ : Tensor)
    (hτ : StressL2 τ) (hσ : StressL2 σ) :
    spectrumIntegral (ι := I3 × I3) k d (fun ξ p => tensorSpectrum (τ + σ) ξ p.1 p.2) ≤
      2 * (spectrumIntegral (ι := I3 × I3) k d (fun ξ p => tensorSpectrum τ ξ p.1 p.2) +
        spectrumIntegral (ι := I3 × I3) k d (fun ξ p => tensorSpectrum σ ξ p.1 p.2)) := by
  unfold spectrumIntegral
  have hmeas : AEMeasurable (fun ξ => sobolevWeight k d ξ *
      (∑ p : I3 × I3, ENNReal.ofReal (‖tensorSpectrum τ ξ p.1 p.2‖ ^ 2))) volume :=
    (measurable_sobolevWeight k d).aemeasurable.mul
      (aemeasurable_tensorSpectrum_density_prod τ)
  calc
    ∫⁻ ξ, sobolevWeight k d ξ *
        (∑ p : I3 × I3, ENNReal.ofReal (‖tensorSpectrum (τ + σ) ξ p.1 p.2‖ ^ 2))
        ≤ ∫⁻ ξ, sobolevWeight k d ξ *
            (2 * ((∑ p : I3 × I3, ENNReal.ofReal (‖tensorSpectrum τ ξ p.1 p.2‖ ^ 2)) +
              (∑ p : I3 × I3, ENNReal.ofReal (‖tensorSpectrum σ ξ p.1 p.2‖ ^ 2)))) := by
          apply lintegral_mono_ae
          filter_upwards [tensorDensity_add_le hτ hσ] with ξ hξ
          exact mul_le_mul_right hξ (sobolevWeight k d ξ)
    _ = 2 * ((∫⁻ ξ, sobolevWeight k d ξ *
            (∑ p : I3 × I3, ENNReal.ofReal (‖tensorSpectrum τ ξ p.1 p.2‖ ^ 2))) +
          (∫⁻ ξ, sobolevWeight k d ξ *
            (∑ p : I3 × I3, ENNReal.ofReal (‖tensorSpectrum σ ξ p.1 p.2‖ ^ 2)))) := by
          have hpt : ∀ ξ, sobolevWeight k d ξ *
              (2 * ((∑ p : I3 × I3, ENNReal.ofReal (‖tensorSpectrum τ ξ p.1 p.2‖ ^ 2)) +
                (∑ p : I3 × I3, ENNReal.ofReal (‖tensorSpectrum σ ξ p.1 p.2‖ ^ 2)))) =
              2 * (sobolevWeight k d ξ *
                  (∑ p : I3 × I3, ENNReal.ofReal (‖tensorSpectrum τ ξ p.1 p.2‖ ^ 2)) +
                sobolevWeight k d ξ *
                  (∑ p : I3 × I3, ENNReal.ofReal (‖tensorSpectrum σ ξ p.1 p.2‖ ^ 2))) := by
            intro ξ
            ring
          calc ∫⁻ ξ, sobolevWeight k d ξ *
                (2 * ((∑ p : I3 × I3, ENNReal.ofReal (‖tensorSpectrum τ ξ p.1 p.2‖ ^ 2)) +
                  (∑ p : I3 × I3, ENNReal.ofReal (‖tensorSpectrum σ ξ p.1 p.2‖ ^ 2))))
              = ∫⁻ ξ, 2 * (sobolevWeight k d ξ *
                    (∑ p : I3 × I3, ENNReal.ofReal (‖tensorSpectrum τ ξ p.1 p.2‖ ^ 2)) +
                  sobolevWeight k d ξ *
                    (∑ p : I3 × I3, ENNReal.ofReal (‖tensorSpectrum σ ξ p.1 p.2‖ ^ 2))) := by
                  apply lintegral_congr
                  exact hpt
            _ = 2 * ∫⁻ ξ, (sobolevWeight k d ξ *
                    (∑ p : I3 × I3, ENNReal.ofReal (‖tensorSpectrum τ ξ p.1 p.2‖ ^ 2)) +
                  sobolevWeight k d ξ *
                    (∑ p : I3 × I3, ENNReal.ofReal (‖tensorSpectrum σ ξ p.1 p.2‖ ^ 2))) := by
                  exact lintegral_const_mul' 2 _ (by norm_num)
            _ = 2 * ((∫⁻ ξ, sobolevWeight k d ξ *
                    (∑ p : I3 × I3, ENNReal.ofReal (‖tensorSpectrum τ ξ p.1 p.2‖ ^ 2))) +
                  (∫⁻ ξ, sobolevWeight k d ξ *
                    (∑ p : I3 × I3, ENNReal.ofReal (‖tensorSpectrum σ ξ p.1 p.2‖ ^ 2)))) := by
                  congr 1
                  exact lintegral_add_left' hmeas (fun ξ => sobolevWeight k d ξ *
                    (∑ p : I3 × I3, ENNReal.ofReal (‖tensorSpectrum σ ξ p.1 p.2‖ ^ 2)))

/-! ## The triangle inequality -/

/-- The squared tensor Sobolev norm satisfies the triangle inequality with constant `2`.
No `StressL2` hypothesis is imposed: if either input fails it, the right-hand side is `∞`. -/
theorem tensorSobolevSq_add_le (k : ℕ) (d : ℤ) (τ σ : Tensor) :
    tensorSobolevSq k d (τ + σ) ≤
      2 * (tensorSobolevSq k d τ + tensorSobolevSq k d σ) := by
  by_cases hτ : StressL2 τ
  · by_cases hσ : StressL2 σ
    · have hτσ : StressL2 (τ + σ) := stressL2_add hτ hσ
      unfold tensorSobolevSq
      rw [ite_eq_left hτσ, ite_eq_left hτ, ite_eq_left hσ]
      exact spectrumIntegral_add_le k d τ σ hτ hσ
    · have hσtop : tensorSobolevSq k d σ = ∞ := by
        unfold tensorSobolevSq
        rw [ite_eq_right hσ]
      rw [hσtop]
      calc tensorSobolevSq k d (τ + σ) ≤ ∞ := le_top
        _ = 2 * (tensorSobolevSq k d τ + ∞) := by simp
  · have hτtop : tensorSobolevSq k d τ = ∞ := by
      unfold tensorSobolevSq
      rw [ite_eq_right hτ]
    rw [hτtop]
    calc tensorSobolevSq k d (τ + σ) ≤ ∞ := le_top
      _ = 2 * (∞ + tensorSobolevSq k d σ) := by simp

/-- Square-root form of the triangle inequality for the small-data norm `hMinusOne3Tensor`:
the same constant `2` is enough for downstream initial-data estimates. -/
theorem hMinusOne3Tensor_add_le (τ σ : Tensor) :
    hMinusOne3Tensor (τ + σ) ≤ 2 * (hMinusOne3Tensor τ + hMinusOne3Tensor σ) := by
  have hsq : tensorSobolevSq 3 (-1) (τ + σ) ≤
      2 * (tensorSobolevSq 3 (-1) τ + tensorSobolevSq 3 (-1) σ) :=
    tensorSobolevSq_add_le 3 (-1) τ σ
  calc
    hMinusOne3Tensor (τ + σ)
        = (tensorSobolevSq 3 (-1) (τ + σ)) ^ (1 / 2 : ℝ) := rfl
    _ ≤ (2 * (tensorSobolevSq 3 (-1) τ + tensorSobolevSq 3 (-1) σ)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (z := (1 / 2 : ℝ)) hsq (by norm_num)
    _ = 2 ^ (1 / 2 : ℝ) *
          (tensorSobolevSq 3 (-1) τ + tensorSobolevSq 3 (-1) σ) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    _ ≤ 2 * ((tensorSobolevSq 3 (-1) τ) ^ (1 / 2 : ℝ) +
          (tensorSobolevSq 3 (-1) σ) ^ (1 / 2 : ℝ)) := by
        calc 2 ^ (1 / 2 : ℝ) *
              (tensorSobolevSq 3 (-1) τ + tensorSobolevSq 3 (-1) σ) ^ (1 / 2 : ℝ)
            ≤ 2 ^ (1 / 2 : ℝ) *
                ((tensorSobolevSq 3 (-1) τ) ^ (1 / 2 : ℝ) +
                  (tensorSobolevSq 3 (-1) σ) ^ (1 / 2 : ℝ)) := by
                exact mul_le_mul_right
                  (ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)) _
          _ ≤ 2 * ((tensorSobolevSq 3 (-1) τ) ^ (1 / 2 : ℝ) +
                (tensorSobolevSq 3 (-1) σ) ^ (1 / 2 : ℝ)) := by
                have h2 : (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) ≤ 2 := by
                  calc (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) ≤ (2 : ℝ≥0∞) ^ (1 : ℝ) :=
                        ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                    _ = 2 := ENNReal.rpow_one 2
                exact mul_le_mul_left h2 _
    _ = 2 * (hMinusOne3Tensor τ + hMinusOne3Tensor σ) := rfl

end OldroydB
