module

public import OldroydB.Energy
public import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Geometric interpolation for the suprema and time integrals of Zhu §3

This module isolates the reusable analytic core of the interpolation `E₁ ≲ √E₀ √E₂` used in
Zhu's energy estimates.  The level and dissipation functions are arbitrary nonnegative
extended-valued functions `ℝ → ℝ≥0∞`; the time weight `1 + s` is already part of them, so no
weight occurs below.  The level function is controlled pointwise on `Icc 0 t` and the
dissipation function almost everywhere for `timeMeasure t`, which is exactly the form the
downstream estimates supply.

Nothing here replaces the pointwise supremum by an essential supremum, turns an infinite
integral into a real number, or assumes the input energies finite.  The constant `2 * C` is
deliberately not optimal: the sharp constant of this combination is `C`.
-/

@[expose] public noncomputable section

namespace OldroydB

open MeasureTheory
open scoped ENNReal NNReal

/-- `x ↦ x ^ (1/2)` is monotone on `ℝ≥0∞`. -/
lemma monotone_rpow_half : Monotone fun x : ℝ≥0∞ => x ^ (1 / 2 : ℝ) :=
  fun _ _ h => ENNReal.rpow_le_rpow h (by norm_num)

/-- Cauchy–Schwarz for half powers: Hölder's inequality with exponents `1 / 2` and `1 / 2`. -/
lemma lintegral_rpow_half_mul_rpow_half_le {f g : ℝ → ℝ≥0∞} {μ : Measure ℝ}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    ∫⁻ s, f s ^ (1 / 2 : ℝ) * g s ^ (1 / 2 : ℝ) ∂μ ≤
      (∫⁻ s, f s ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ s, g s ∂μ) ^ (1 / 2 : ℝ) :=
  ENNReal.lintegral_mul_norm_pow_le hf hg (by norm_num) (by norm_num) (by norm_num)

/-- An almost-everywhere geometric bound on the dissipation integrands passes to the time
integral, with the geometric mean of the two input integrals. -/
lemma lintegral_geometric_interpolation {C : ℝ≥0∞} {D0 D1 D2 : ℝ → ℝ≥0∞} {μ : Measure ℝ}
    (hD : D1 ≤ᵐ[μ] fun s => C * D0 s ^ (1 / 2 : ℝ) * D2 s ^ (1 / 2 : ℝ))
    (hD0 : AEMeasurable D0 μ) (hD2 : AEMeasurable D2 μ) :
    ∫⁻ s, D1 s ∂μ ≤ C * (∫⁻ s, D0 s ∂μ) ^ (1 / 2 : ℝ) *
      (∫⁻ s, D2 s ∂μ) ^ (1 / 2 : ℝ) := by
  calc ∫⁻ s, D1 s ∂μ
      ≤ ∫⁻ s, C * D0 s ^ (1 / 2 : ℝ) * D2 s ^ (1 / 2 : ℝ) ∂μ := lintegral_mono_ae hD
    _ = C * ∫⁻ s, D0 s ^ (1 / 2 : ℝ) * D2 s ^ (1 / 2 : ℝ) ∂μ := by
        rw [show (fun s => C * D0 s ^ (1 / 2 : ℝ) * D2 s ^ (1 / 2 : ℝ)) =
            fun s => C * (D0 s ^ (1 / 2 : ℝ) * D2 s ^ (1 / 2 : ℝ)) by
          funext s
          rw [mul_assoc]]
        exact lintegral_const_mul'' C ((hD0.pow_const _).mul (hD2.pow_const _))
    _ ≤ C * ((∫⁻ s, D0 s ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ s, D2 s ∂μ) ^ (1 / 2 : ℝ)) :=
        mul_le_mul' le_rfl (lintegral_rpow_half_mul_rpow_half_le hD0 hD2)
    _ = C * (∫⁻ s, D0 s ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ s, D2 s ∂μ) ^ (1 / 2 : ℝ) :=
        (mul_assoc C _ _).symm

/-- A pointwise geometric level bound on `Icc 0 t` passes to the pointwise supremum. -/
lemma iSup_geometric_interpolation {C : ℝ≥0∞} {L0 L1 L2 : ℝ → ℝ≥0∞} {t : ℝ}
    (hL : ∀ s ∈ Set.Icc (0 : ℝ) t, L1 s ≤ C * L0 s ^ (1 / 2 : ℝ) * L2 s ^ (1 / 2 : ℝ)) :
    (⨆ s : Set.Icc (0 : ℝ) t, L1 s) ≤ C * (⨆ s : Set.Icc (0 : ℝ) t, L0 s) ^ (1 / 2 : ℝ) *
      (⨆ s : Set.Icc (0 : ℝ) t, L2 s) ^ (1 / 2 : ℝ) := by
  refine iSup_le fun s => ?_
  have h0 : L0 s ^ (1 / 2 : ℝ) ≤ (⨆ s : Set.Icc (0 : ℝ) t, L0 s) ^ (1 / 2 : ℝ) :=
    monotone_rpow_half (le_iSup (fun s : Set.Icc (0 : ℝ) t => L0 s) s)
  have h2 : L2 s ^ (1 / 2 : ℝ) ≤ (⨆ s : Set.Icc (0 : ℝ) t, L2 s) ^ (1 / 2 : ℝ) :=
    monotone_rpow_half (le_iSup (fun s : Set.Icc (0 : ℝ) t => L2 s) s)
  calc L1 s ≤ C * L0 s ^ (1 / 2 : ℝ) * L2 s ^ (1 / 2 : ℝ) := hL s s.2
    _ ≤ C * (⨆ s : Set.Icc (0 : ℝ) t, L0 s) ^ (1 / 2 : ℝ) *
          (⨆ s : Set.Icc (0 : ℝ) t, L2 s) ^ (1 / 2 : ℝ) :=
        mul_le_mul' (mul_le_mul' le_rfl h0) h2

/-- Geometric interpolation of the time dissipation integral. -/
lemma dissipationIntegral_geometric_interpolation {C : ℝ≥0∞} {D0 D1 D2 : ℝ → ℝ≥0∞}
    {t : ℝ} (hD : D1 ≤ᵐ[timeMeasure t] fun s => C * D0 s ^ (1 / 2 : ℝ) * D2 s ^ (1 / 2 : ℝ))
    (hD0 : AEMeasurable D0 (timeMeasure t)) (hD1 : AEMeasurable D1 (timeMeasure t))
    (hD2 : AEMeasurable D2 (timeMeasure t)) :
    dissipationIntegral D1 t ≤ C * (dissipationIntegral D0 t) ^ (1 / 2 : ℝ) *
      (dissipationIntegral D2 t) ^ (1 / 2 : ℝ) := by
  rw [dissipationIntegral, ite_eq_left hD1, dissipationIntegral, ite_eq_left hD0,
    dissipationIntegral, ite_eq_left hD2]
  exact lintegral_geometric_interpolation hD hD0 hD2

/-- The final algebraic step: a sum of two geometric products is bounded by `2 * C` times the
geometric product of the two total energies.  No finiteness is needed. -/
lemma add_mul_geometric_le (C S0 S2 I0 I2 E0 E2 : ℝ≥0∞)
    (hS0 : S0 ≤ E0) (hS2 : S2 ≤ E2) (hI0 : I0 ≤ E0) (hI2 : I2 ≤ E2) :
    C * S0 * S2 + C * I0 * I2 ≤ (2 * C) * E0 * E2 := by
  calc C * S0 * S2 + C * I0 * I2 ≤ C * E0 * E2 + C * E0 * E2 := by gcongr
    _ = (2 * C) * E0 * E2 := by ring

/-- Geometric interpolation for `supIntegralEnergy`: level and dissipation functions that are
each controlled by the geometric mean of two neighbours obey the same interpolation for the
pointwise-supremum-plus-time-integral energy, with constant `2 * C`. -/
theorem supIntegralEnergy_geometric_interpolation (C : ℝ≥0∞)
    {L0 L1 L2 D0 D1 D2 : ℝ → ℝ≥0∞} {t : ℝ}
    (hL : ∀ s ∈ Set.Icc (0 : ℝ) t, L1 s ≤ C * L0 s ^ (1 / 2 : ℝ) * L2 s ^ (1 / 2 : ℝ))
    (hD : ∀ᵐ s ∂(timeMeasure t),
      D1 s ≤ C * D0 s ^ (1 / 2 : ℝ) * D2 s ^ (1 / 2 : ℝ))
    (hD0 : AEMeasurable D0 (timeMeasure t)) (hD1 : AEMeasurable D1 (timeMeasure t))
    (hD2 : AEMeasurable D2 (timeMeasure t)) :
    supIntegralEnergy L1 D1 t ≤ (2 * C) * (supIntegralEnergy L0 D0 t) ^ (1 / 2 : ℝ) *
      (supIntegralEnergy L2 D2 t) ^ (1 / 2 : ℝ) := by
  have hS := iSup_geometric_interpolation hL
  have hI := dissipationIntegral_geometric_interpolation hD hD0 hD1 hD2
  have hS0 : (⨆ s : Set.Icc (0 : ℝ) t, L0 s) ^ (1 / 2 : ℝ) ≤
      (supIntegralEnergy L0 D0 t) ^ (1 / 2 : ℝ) :=
    monotone_rpow_half (le_add_right le_rfl)
  have hS2 : (⨆ s : Set.Icc (0 : ℝ) t, L2 s) ^ (1 / 2 : ℝ) ≤
      (supIntegralEnergy L2 D2 t) ^ (1 / 2 : ℝ) :=
    monotone_rpow_half (le_add_right le_rfl)
  have hI0 : (dissipationIntegral D0 t) ^ (1 / 2 : ℝ) ≤
      (supIntegralEnergy L0 D0 t) ^ (1 / 2 : ℝ) :=
    monotone_rpow_half (le_add_left le_rfl)
  have hI2 : (dissipationIntegral D2 t) ^ (1 / 2 : ℝ) ≤
      (supIntegralEnergy L2 D2 t) ^ (1 / 2 : ℝ) :=
    monotone_rpow_half (le_add_left le_rfl)
  rw [show supIntegralEnergy L1 D1 t =
      (⨆ s : Set.Icc (0 : ℝ) t, L1 s) + dissipationIntegral D1 t from rfl]
  calc (⨆ s : Set.Icc (0 : ℝ) t, L1 s) + dissipationIntegral D1 t
      ≤ C * (⨆ s : Set.Icc (0 : ℝ) t, L0 s) ^ (1 / 2 : ℝ) *
            (⨆ s : Set.Icc (0 : ℝ) t, L2 s) ^ (1 / 2 : ℝ) +
          C * (dissipationIntegral D0 t) ^ (1 / 2 : ℝ) *
            (dissipationIntegral D2 t) ^ (1 / 2 : ℝ) := add_le_add hS hI
    _ ≤ (2 * C) * (supIntegralEnergy L0 D0 t) ^ (1 / 2 : ℝ) *
          (supIntegralEnergy L2 D2 t) ^ (1 / 2 : ℝ) :=
        add_mul_geometric_le C _ _ _ _ _ _ hS0 hS2 hI0 hI2

/-- `ℝ≥0`-valued constant version of `supIntegralEnergy_geometric_interpolation`. -/
theorem supIntegralEnergy_geometric_interpolation_nnreal (C : ℝ≥0)
    {L0 L1 L2 D0 D1 D2 : ℝ → ℝ≥0∞} {t : ℝ}
    (hL : ∀ s ∈ Set.Icc (0 : ℝ) t,
      L1 s ≤ (C : ℝ≥0∞) * L0 s ^ (1 / 2 : ℝ) * L2 s ^ (1 / 2 : ℝ))
    (hD : ∀ᵐ s ∂(timeMeasure t),
      D1 s ≤ (C : ℝ≥0∞) * D0 s ^ (1 / 2 : ℝ) * D2 s ^ (1 / 2 : ℝ))
    (hD0 : AEMeasurable D0 (timeMeasure t)) (hD1 : AEMeasurable D1 (timeMeasure t))
    (hD2 : AEMeasurable D2 (timeMeasure t)) :
    supIntegralEnergy L1 D1 t ≤ (2 * (C : ℝ≥0∞)) * (supIntegralEnergy L0 D0 t) ^ (1 / 2 : ℝ) *
      (supIntegralEnergy L2 D2 t) ^ (1 / 2 : ℝ) :=
  supIntegralEnergy_geometric_interpolation (C : ℝ≥0∞) hL hD hD0 hD1 hD2

end OldroydB
