module

public import OldroydB.EnergyInterpolationTime
public import OldroydB.EnergyInterpolationSpatial
public import OldroydB.EnergyInterpolationStress
public import OldroydB.SpectralMeasurable
import Mathlib.Tactic.Ring

/-!
# Interpolation immediately below (3.2) of Zhu (JFA 2018)

Zhu's a priori estimates use the frequency-level interpolation `E₁ ≲ √E₀ √E₂`.  This module
assembles the unconditional statement

`energy1 u τ t ≤ C (energy0 u τ t) ^ (1/2) (energy2 u τ t) ^ (1/2)`

with a single positive finite constant.  The level block and the dissipation block are
handled separately.

* The level bound is pointwise in time: each of the two summands of the `E₁` level
  (`vectorSobolevSq 2 0` and `2 * pDivSobolevSq 2 (-1)`) is estimated by the geometric
  means of the corresponding `E₀` and `E₂` level summands.  Monotonicity of sums in
  `ℝ≥0∞` then bounds the sum by `8` times the geometric mean of the two sums, and the
  factor `timeWeight s` is split with `(timeWeight s ^ 2) ^ (1/2) = timeWeight s`.
* The dissipation bound is the same computation with `vectorSobolevSq 2 1` and
  `pDivSobolevSq 1 0`; it holds at every time, hence almost everywhere for `timeMeasure t`.
* The time-supremum/integral tool `supIntegralEnergy_geometric_interpolation` produces the
  final constant `2 * 8 = 16`.

The measurability of the three dissipation functions is supplied by the hypotheses
`EnergyTimeMeasurable`, and the measurability of all spectral densities is unconditional by
`OldroydB.SpectralMeasurable`, so the finiteness hypotheses on `energy0` and `energy2` are
not needed (they are kept for statement fidelity and unused).  No `∞.toReal` conversion,
pointwise-supremum replacement, or smallness assumption is used.
-/

@[expose] public noncomputable section

namespace OldroydB

open MeasureTheory
open scoped BigOperators ENNReal NNReal

/-- `v ≤ u + 2 * v` in `ℝ≥0∞`, used to bound the half power of `v` by that of `u + 2v`. -/
lemma le_add_two_mul (v u : ℝ≥0∞) : v ≤ u + 2 * v := by
  calc v = 1 * v := (one_mul v).symm
    _ ≤ 2 * v := by gcongr; norm_num
    _ ≤ u + 2 * v := le_add_left le_rfl

/-- Level block: two geometric products with coefficients `1` and `2` are bounded by `8`
times `(x + y) ^ (1/2) (tw ^ 2 * (u + 2 * v)) ^ (1/2)`. -/
lemma timeWeight_mul_add_two_mul_le (tw a c x y u v : ℝ≥0∞)
    (ha : a ≤ 2 * x ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ))
    (hc : c ≤ 2 * y ^ (1 / 2 : ℝ) * v ^ (1 / 2 : ℝ)) :
    tw * (a + 2 * c) ≤ (8 : ℝ≥0∞) * (x + y) ^ (1 / 2 : ℝ) *
      (tw ^ 2 * (u + 2 * v)) ^ (1 / 2 : ℝ) := by
  have hx : x ^ (1 / 2 : ℝ) ≤ (x + y) ^ (1 / 2 : ℝ) :=
    monotone_rpow_half (le_add_right le_rfl)
  have hy : y ^ (1 / 2 : ℝ) ≤ (x + y) ^ (1 / 2 : ℝ) :=
    monotone_rpow_half (le_add_left le_rfl)
  have hu : u ^ (1 / 2 : ℝ) ≤ (u + 2 * v) ^ (1 / 2 : ℝ) :=
    monotone_rpow_half (le_add_right le_rfl)
  have hv : v ^ (1 / 2 : ℝ) ≤ (u + 2 * v) ^ (1 / 2 : ℝ) :=
    monotone_rpow_half (le_add_two_mul v u)
  have ha' : a ≤ 2 * ((x + y) ^ (1 / 2 : ℝ) * (u + 2 * v) ^ (1 / 2 : ℝ)) := by
    calc a ≤ 2 * x ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) := ha
      _ = 2 * (x ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ)) := by ring
      _ ≤ 2 * ((x + y) ^ (1 / 2 : ℝ) * (u + 2 * v) ^ (1 / 2 : ℝ)) := by gcongr
  have hc' : 2 * c ≤ 4 * ((x + y) ^ (1 / 2 : ℝ) * (u + 2 * v) ^ (1 / 2 : ℝ)) := by
    calc 2 * c ≤ 2 * (2 * y ^ (1 / 2 : ℝ) * v ^ (1 / 2 : ℝ)) := by gcongr
      _ = 4 * (y ^ (1 / 2 : ℝ) * v ^ (1 / 2 : ℝ)) := by ring
      _ ≤ 4 * ((x + y) ^ (1 / 2 : ℝ) * (u + 2 * v) ^ (1 / 2 : ℝ)) := by gcongr
  have hsum : a + 2 * c ≤
      8 * ((x + y) ^ (1 / 2 : ℝ) * (u + 2 * v) ^ (1 / 2 : ℝ)) := by
    calc a + 2 * c ≤ 2 * ((x + y) ^ (1 / 2 : ℝ) * (u + 2 * v) ^ (1 / 2 : ℝ)) +
          4 * ((x + y) ^ (1 / 2 : ℝ) * (u + 2 * v) ^ (1 / 2 : ℝ)) :=
          add_le_add ha' hc'
      _ = 6 * ((x + y) ^ (1 / 2 : ℝ) * (u + 2 * v) ^ (1 / 2 : ℝ)) := by ring
      _ ≤ 8 * ((x + y) ^ (1 / 2 : ℝ) * (u + 2 * v) ^ (1 / 2 : ℝ)) := by
          gcongr
          norm_num
  calc tw * (a + 2 * c) ≤
        tw * (8 * ((x + y) ^ (1 / 2 : ℝ) * (u + 2 * v) ^ (1 / 2 : ℝ))) :=
        mul_le_mul_right hsum tw
    _ = 8 * (x + y) ^ (1 / 2 : ℝ) * (tw ^ 2 * (u + 2 * v)) ^ (1 / 2 : ℝ) := by
        rw [rpow_half_mul_rpow_half, sq_rpow_half]
        ring

/-- Dissipation block: two geometric products are bounded by `8` times
`(x + y) ^ (1/2) (tw ^ 2 * (u + v)) ^ (1/2)`. -/
lemma timeWeight_mul_add_le (tw a c x y u v : ℝ≥0∞)
    (ha : a ≤ 2 * x ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ))
    (hc : c ≤ 2 * y ^ (1 / 2 : ℝ) * v ^ (1 / 2 : ℝ)) :
    tw * (a + c) ≤ (8 : ℝ≥0∞) * (x + y) ^ (1 / 2 : ℝ) *
      (tw ^ 2 * (u + v)) ^ (1 / 2 : ℝ) := by
  have hx : x ^ (1 / 2 : ℝ) ≤ (x + y) ^ (1 / 2 : ℝ) :=
    monotone_rpow_half (le_add_right le_rfl)
  have hy : y ^ (1 / 2 : ℝ) ≤ (x + y) ^ (1 / 2 : ℝ) :=
    monotone_rpow_half (le_add_left le_rfl)
  have hu : u ^ (1 / 2 : ℝ) ≤ (u + v) ^ (1 / 2 : ℝ) :=
    monotone_rpow_half (le_add_right le_rfl)
  have hv : v ^ (1 / 2 : ℝ) ≤ (u + v) ^ (1 / 2 : ℝ) :=
    monotone_rpow_half (le_add_left le_rfl)
  have ha' : a ≤ 2 * ((x + y) ^ (1 / 2 : ℝ) * (u + v) ^ (1 / 2 : ℝ)) := by
    calc a ≤ 2 * x ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) := ha
      _ = 2 * (x ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ)) := by ring
      _ ≤ 2 * ((x + y) ^ (1 / 2 : ℝ) * (u + v) ^ (1 / 2 : ℝ)) := by gcongr
  have hc' : c ≤ 2 * ((x + y) ^ (1 / 2 : ℝ) * (u + v) ^ (1 / 2 : ℝ)) := by
    calc c ≤ 2 * y ^ (1 / 2 : ℝ) * v ^ (1 / 2 : ℝ) := hc
      _ = 2 * (y ^ (1 / 2 : ℝ) * v ^ (1 / 2 : ℝ)) := by ring
      _ ≤ 2 * ((x + y) ^ (1 / 2 : ℝ) * (u + v) ^ (1 / 2 : ℝ)) := by gcongr
  have hsum : a + c ≤ 8 * ((x + y) ^ (1 / 2 : ℝ) * (u + v) ^ (1 / 2 : ℝ)) := by
    calc a + c ≤ 2 * ((x + y) ^ (1 / 2 : ℝ) * (u + v) ^ (1 / 2 : ℝ)) +
          2 * ((x + y) ^ (1 / 2 : ℝ) * (u + v) ^ (1 / 2 : ℝ)) := add_le_add ha' hc'
      _ = 4 * ((x + y) ^ (1 / 2 : ℝ) * (u + v) ^ (1 / 2 : ℝ)) := by ring
      _ ≤ 8 * ((x + y) ^ (1 / 2 : ℝ) * (u + v) ^ (1 / 2 : ℝ)) := by
          gcongr
          norm_num
  calc tw * (a + c) ≤ tw * (8 * ((x + y) ^ (1 / 2 : ℝ) * (u + v) ^ (1 / 2 : ℝ))) :=
        mul_le_mul_right hsum tw
    _ = 8 * (x + y) ^ (1 / 2 : ℝ) * (tw ^ 2 * (u + v)) ^ (1 / 2 : ℝ) := by
        rw [rpow_half_mul_rpow_half, sq_rpow_half]
        ring

/-- Pointwise interpolation of the level functions, with constant `8`. -/
lemma energy1Level_le (u : ℝ → Vector) (τ : ℝ → Tensor) (s : ℝ) :
    energy1Level u τ s ≤ (8 : ℝ≥0∞) * (energy0Level u τ s) ^ (1 / 2 : ℝ) *
      (energy2Level u τ s) ^ (1 / 2 : ℝ) := by
  rw [energy1Level, energy0Level, energy2Level]
  exact timeWeight_mul_add_two_mul_le (timeWeight s) _ _ _ _ _ _
    (vectorSobolevSq_two_zero_geometric (aemeasurable_vectorSpectrum_density (u s)))
    (pDivSobolevSq_two_neg_one_geometric
      (show AEMeasurable (tensorDensity (τ s)) volume from
        aemeasurable_tensorSpectrum_density_prod (τ s))
      (show AEMeasurable (pDivDensity (τ s)) volume from
        aemeasurable_pDivSpectrum_density (τ s)))

/-- Pointwise interpolation of the dissipation functions, with constant `8`. -/
lemma energy1Dissipation_le (u : ℝ → Vector) (τ : ℝ → Tensor) (s : ℝ) :
    energy1Dissipation u τ s ≤ (8 : ℝ≥0∞) * (energy0Dissipation u τ s) ^ (1 / 2 : ℝ) *
      (energy2Dissipation u τ s) ^ (1 / 2 : ℝ) := by
  rw [energy1Dissipation, energy0Dissipation, energy2Dissipation]
  exact timeWeight_mul_add_le (timeWeight s) _ _ _ _ _ _
    (vectorSobolevSq_two_one_geometric (aemeasurable_vectorSpectrum_density (u s)))
    (pDivSobolevSq_one_zero_geometric
      (show AEMeasurable (pDivDensity (τ s)) volume from
        aemeasurable_pDivSpectrum_density (τ s)))

/-- The dissipation interpolation holds at every time, so in particular almost everywhere
for `timeMeasure t`. -/
lemma ae_energy1Dissipation_le (u : ℝ → Vector) (τ : ℝ → Tensor) (t : ℝ) :
    ∀ᵐ s ∂(timeMeasure t), energy1Dissipation u τ s ≤ (8 : ℝ≥0∞) *
      (energy0Dissipation u τ s) ^ (1 / 2 : ℝ) *
        (energy2Dissipation u τ s) ^ (1 / 2 : ℝ) :=
  Filter.Eventually.of_forall fun s => energy1Dissipation_le u τ s

/-- Interpolation immediately below (3.2) of Zhu (JFA 2018): there is a positive finite
constant `C` such that `energy1 u τ t ≤ C √(energy0 u τ t) √(energy2 u τ t)`. -/
theorem energy_interpolation : ∃ C : ℝ≥0, 0 < C ∧
    ∀ (u : ℝ → Vector) (τ : ℝ → Tensor) (t : ℝ), 0 ≤ t →
      EnergyTimeMeasurable u τ t → energy0 u τ t < ⊤ → energy2 u τ t < ⊤ →
      energy1 u τ t ≤ (C : ℝ≥0∞) * energy0 u τ t ^ (1 / 2 : ℝ) *
        energy2 u τ t ^ (1 / 2 : ℝ) := by
  refine ⟨16, by norm_num, ?_⟩
  intro u τ t _ht hmeas _he0 _he2
  have htime := supIntegralEnergy_geometric_interpolation (C := (8 : ℝ≥0∞))
    (L0 := energy0Level u τ) (L1 := energy1Level u τ) (L2 := energy2Level u τ)
    (D0 := energy0Dissipation u τ) (D1 := energy1Dissipation u τ)
    (D2 := energy2Dissipation u τ)
    (fun s _ => energy1Level_le u τ s) (ae_energy1Dissipation_le u τ t)
    hmeas.1 hmeas.2.1 hmeas.2.2
  calc energy1 u τ t ≤ (2 * (8 : ℝ≥0∞)) * energy0 u τ t ^ (1 / 2 : ℝ) *
        energy2 u τ t ^ (1 / 2 : ℝ) := htime
    _ = ((16 : ℝ≥0) : ℝ≥0∞) * energy0 u τ t ^ (1 / 2 : ℝ) *
        energy2 u τ t ^ (1 / 2 : ℝ) := by
        rw [show (2 * (8 : ℝ≥0∞)) = ((16 : ℝ≥0) : ℝ≥0∞) by norm_num]

end OldroydB
