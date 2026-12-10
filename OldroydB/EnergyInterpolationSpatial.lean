module

public import OldroydB.Energy
public import OldroydB.EnergyInterpolationWeights
public import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Geometric interpolation of the spectral integrals of Zhu §3

The weights of `OldroydB.Energy` satisfy the pointwise inequalities proved in
`OldroydB.EnergyInterpolationWeights`; this module integrates them against one common
spectral density.  The general statement is: if `W₁² ≤ 2 W₀ W₂` almost everywhere and `d`
is a measurable nonnegative density, then

`∫ W₁ d ≤ 2 (∫ W₀ d) ^ (1/2) (∫ W₂ d) ^ (1/2)`.

The proof takes square roots, moves the common density inside the half powers, and applies
Hölder's inequality with exponents `1/2, 1/2` (`ENNReal.lintegral_mul_norm_pow_le`).  For
the energy functionals the weights are the `sobolevWeight`s and the density is the sum of
the squared moduli of the spectrum.  The three instances below are the velocity level
`vectorSobolevSq 2 0`, the velocity dissipation `vectorSobolevSq 2 1`, and the stress
dissipation `pDivSobolevSq 1 0`.  The stress level is not included here: its pointwise
input `|ŵ|² ≤ r² |τ̂|²` is a separate projection bound.

The point `ξ = 0`, where the pointwise weight inequalities only hold under `ξ ≠ 0`, is
Lebesgue-null.  The definitions in `OldroydB.Energy` do not by themselves give
measurability of a spectrum, so the corresponding `AEMeasurable` hypothesis on the spectral
density is explicit in every spectral statement.
-/

@[expose] public noncomputable section

namespace OldroydB

open MeasureTheory
open scoped BigOperators ENNReal

/-- The half power of `2` is at most `2`, so the constant `2` absorbs the `√2` coming from
`W₁² ≤ 2 W₀ W₂`. -/
lemma rpow_half_two_le_two : (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) ≤ 2 := by
  calc (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) ≤ (2 : ℝ≥0∞) ^ (1 : ℝ) :=
        ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = 2 := ENNReal.rpow_one 2

/-- Square roots cancel squares: `(x²) ^ (1/2) = x` for `x : ℝ≥0∞`. -/
lemma sq_rpow_half (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- The half power distributes over a product of extended nonnegative reals. -/
lemma rpow_half_mul_rpow_half (x y : ℝ≥0∞) :
    (x * y) ^ (1 / 2 : ℝ) = x ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) :=
  ENNReal.mul_rpow_of_nonneg x y (by norm_num)

/-- A pointwise squared geometric bound integrates to a geometric bound on the integrals.
This is Hölder with exponents `1/2, 1/2` after taking square roots. -/
theorem lintegral_geometric_of_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {V0 V1 V2 : α → ℝ≥0∞}
    (hV : ∀ᵐ x ∂μ, V1 x ^ 2 ≤ 2 * V0 x * V2 x)
    (hV0 : AEMeasurable V0 μ) (hV2 : AEMeasurable V2 μ) :
    ∫⁻ x, V1 x ∂μ ≤ 2 * (∫⁻ x, V0 x ∂μ) ^ (1 / 2 : ℝ) *
      (∫⁻ x, V2 x ∂μ) ^ (1 / 2 : ℝ) := by
  calc ∫⁻ x, V1 x ∂μ
      ≤ ∫⁻ x, (2 * V0 x * V2 x) ^ (1 / 2 : ℝ) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hV] with x hx
        rw [← sq_rpow_half (V1 x)]
        exact ENNReal.rpow_le_rpow hx (by norm_num)
    _ ≤ ∫⁻ x, 2 * (V0 x ^ (1 / 2 : ℝ) * V2 x ^ (1 / 2 : ℝ)) ∂μ := by
        refine lintegral_mono fun x => ?_
        calc (2 * V0 x * V2 x) ^ (1 / 2 : ℝ) =
              (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) * (V0 x ^ (1 / 2 : ℝ) * V2 x ^ (1 / 2 : ℝ)) := by
                rw [show 2 * V0 x * V2 x = 2 * (V0 x * V2 x) by ring, rpow_half_mul_rpow_half,
                  rpow_half_mul_rpow_half]
          _ ≤ 2 * (V0 x ^ (1 / 2 : ℝ) * V2 x ^ (1 / 2 : ℝ)) := by
                gcongr
                exact rpow_half_two_le_two
    _ = 2 * ∫⁻ x, V0 x ^ (1 / 2 : ℝ) * V2 x ^ (1 / 2 : ℝ) ∂μ :=
        lintegral_const_mul'' (f := fun x => V0 x ^ (1 / 2 : ℝ) * V2 x ^ (1 / 2 : ℝ)) 2
          ((hV0.pow_const (1 / 2 : ℝ)).mul (hV2.pow_const (1 / 2 : ℝ)))
    _ ≤ 2 * ((∫⁻ x, V0 x ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, V2 x ∂μ) ^ (1 / 2 : ℝ)) := by
        gcongr
        exact ENNReal.lintegral_mul_norm_pow_le hV0 hV2 (by norm_num) (by norm_num) (by norm_num)
    _ = 2 * (∫⁻ x, V0 x ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, V2 x ∂μ) ^ (1 / 2 : ℝ) :=
        (mul_assoc 2 _ _).symm

/-- The squared geometric bound for the weights passes to the density-weighted integrals:
`W₁² ≤ 2 W₀ W₂` a.e. implies `∫ W₁ d ≤ 2 (∫ W₀ d) ^ (1/2) (∫ W₂ d) ^ (1/2)`. -/
theorem lintegral_geometric_of_sq_le_mul_density {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {W0 W1 W2 d : α → ℝ≥0∞}
    (hW : ∀ᵐ x ∂μ, W1 x ^ 2 ≤ 2 * W0 x * W2 x)
    (h0 : AEMeasurable (fun x => W0 x * d x) μ)
    (h2 : AEMeasurable (fun x => W2 x * d x) μ) :
    ∫⁻ x, W1 x * d x ∂μ ≤ 2 * (∫⁻ x, W0 x * d x ∂μ) ^ (1 / 2 : ℝ) *
      (∫⁻ x, W2 x * d x ∂μ) ^ (1 / 2 : ℝ) := by
  refine lintegral_geometric_of_sq_le ?_ h0 h2
  filter_upwards [hW] with x hx
  calc (W1 x * d x) ^ 2 = W1 x ^ 2 * d x ^ 2 := by ring
    _ ≤ (2 * W0 x * W2 x) * d x ^ 2 := by gcongr
    _ = 2 * (W0 x * d x) * (W2 x * d x) := by ring

/-- Each `sobolevWeight` is a measurable function of the frequency. -/
lemma measurable_sobolevWeight (k : ℕ) (d : ℤ) :
    Measurable fun ξ : X => sobolevWeight k d ξ := by
  unfold sobolevWeight absDSymbol
  fun_prop

/-- Almost every frequency is nonzero, since the origin is Lebesgue-null. -/
lemma ae_ne_zero_volume : ∀ᵐ ξ ∂(volume : Measure X), ξ ≠ 0 := by
  rw [MeasureTheory.ae_iff]
  simp

/-- The velocity level weights satisfy `W(2,0)² ≤ 2 W(3,-1) W(1,1)` a.e. -/
lemma ae_sobolevWeight_two_zero_sq_le : ∀ᵐ ξ ∂(volume : Measure X),
    sobolevWeight 2 0 ξ ^ 2 ≤ 2 * sobolevWeight 3 (-1) ξ * sobolevWeight 1 1 ξ := by
  filter_upwards [ae_ne_zero_volume] with ξ hξ
  exact sobolevWeight_two_zero_sq_le ξ hξ

/-- The velocity dissipation weights satisfy `W(2,1)² ≤ 2 W(3,0) W(1,2)` a.e. -/
lemma ae_sobolevWeight_two_one_sq_le : ∀ᵐ ξ ∂(volume : Measure X),
    sobolevWeight 2 1 ξ ^ 2 ≤ 2 * sobolevWeight 3 0 ξ * sobolevWeight 1 2 ξ := by
  filter_upwards [ae_ne_zero_volume] with ξ hξ
  exact sobolevWeight_two_one_sq_le ξ hξ

/-- The stress dissipation weights satisfy `W(1,0)² ≤ 2 W(2,-1) W(0,1)` a.e. -/
lemma ae_sobolevWeight_one_zero_sq_le : ∀ᵐ ξ ∂(volume : Measure X),
    sobolevWeight 1 0 ξ ^ 2 ≤ 2 * sobolevWeight 2 (-1) ξ * sobolevWeight 0 1 ξ := by
  filter_upwards [ae_ne_zero_volume] with ξ hξ
  exact sobolevWeight_one_zero_sq_le ξ hξ

/-- Spectral integral form of the geometric interpolation when the three functionals share
one spectrum `F`: a.e. `W₁² ≤ 2 W₀ W₂` implies
`∫ W₁ |F|² ≤ 2 (∫ W₀ |F|²) ^ (1/2) (∫ W₂ |F|²) ^ (1/2)`. -/
theorem spectrumIntegral_geometric_of_sq_le {ι : Type*} [Fintype ι]
    (F : X → ι → ℂ) {k0 k1 k2 : ℕ} {d0 d1 d2 : ℤ}
    (hW : ∀ᵐ ξ ∂(volume : Measure X),
      sobolevWeight k1 d1 ξ ^ 2 ≤ 2 * sobolevWeight k0 d0 ξ * sobolevWeight k2 d2 ξ)
    (hd : AEMeasurable (fun ξ : X => ∑ i : ι, ENNReal.ofReal (‖F ξ i‖ ^ 2)) volume) :
    spectrumIntegral k1 d1 F ≤ 2 * (spectrumIntegral k0 d0 F) ^ (1 / 2 : ℝ) *
      (spectrumIntegral k2 d2 F) ^ (1 / 2 : ℝ) := by
  unfold spectrumIntegral
  exact lintegral_geometric_of_sq_le_mul_density hW
    ((measurable_sobolevWeight k0 d0).aemeasurable.mul hd)
    ((measurable_sobolevWeight k2 d2).aemeasurable.mul hd)

/-- Velocity level interpolation: `vectorSobolevSq 2 0` is bounded by the geometric mean of
`vectorSobolevSq 3 (-1)` and `vectorSobolevSq 1 1`. -/
theorem vectorSobolevSq_two_zero_geometric {u : Vector}
    (hd : AEMeasurable (fun ξ : X => ∑ i : I3, ENNReal.ofReal (‖vectorSpectrum u ξ i‖ ^ 2))
      volume) :
    vectorSobolevSq 2 0 u ≤ 2 * (vectorSobolevSq 3 (-1) u) ^ (1 / 2 : ℝ) *
      (vectorSobolevSq 1 1 u) ^ (1 / 2 : ℝ) := by
  by_cases h : VelocityL2 u
  · rw [vectorSobolevSq, ite_eq_left h, vectorSobolevSq, ite_eq_left h,
      vectorSobolevSq, ite_eq_left h]
    exact spectrumIntegral_geometric_of_sq_le (vectorSpectrum u)
      ae_sobolevWeight_two_zero_sq_le hd
  · simp [vectorSobolevSq, h]

/-- Velocity dissipation interpolation: `vectorSobolevSq 2 1` is bounded by the geometric
mean of `vectorSobolevSq 3 0` and `vectorSobolevSq 1 2`. -/
theorem vectorSobolevSq_two_one_geometric {u : Vector}
    (hd : AEMeasurable (fun ξ : X => ∑ i : I3, ENNReal.ofReal (‖vectorSpectrum u ξ i‖ ^ 2))
      volume) :
    vectorSobolevSq 2 1 u ≤ 2 * (vectorSobolevSq 3 0 u) ^ (1 / 2 : ℝ) *
      (vectorSobolevSq 1 2 u) ^ (1 / 2 : ℝ) := by
  by_cases h : VelocityL2 u
  · rw [vectorSobolevSq, ite_eq_left h, vectorSobolevSq, ite_eq_left h,
      vectorSobolevSq, ite_eq_left h]
    exact spectrumIntegral_geometric_of_sq_le (vectorSpectrum u)
      ae_sobolevWeight_two_one_sq_le hd
  · simp [vectorSobolevSq, h]

/-- Stress dissipation interpolation: `pDivSobolevSq 1 0` is bounded by the geometric mean
of `pDivSobolevSq 2 (-1)` and `pDivSobolevSq 0 1`. -/
theorem pDivSobolevSq_one_zero_geometric {τ : Tensor}
    (hd : AEMeasurable (fun ξ : X => ∑ i : I3, ENNReal.ofReal (‖pDivSpectrum τ ξ i‖ ^ 2))
      volume) :
    pDivSobolevSq 1 0 τ ≤ 2 * (pDivSobolevSq 2 (-1) τ) ^ (1 / 2 : ℝ) *
      (pDivSobolevSq 0 1 τ) ^ (1 / 2 : ℝ) := by
  by_cases h : StressL2 τ
  · rw [pDivSobolevSq, ite_eq_left h, pDivSobolevSq, ite_eq_left h,
      pDivSobolevSq, ite_eq_left h]
    exact spectrumIntegral_geometric_of_sq_le (pDivSpectrum τ)
      ae_sobolevWeight_one_zero_sq_le hd
  · simp [pDivSobolevSq, h]

end OldroydB
