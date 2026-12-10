module

public import OldroydB.Cauchy
import OldroydB.EnergyInterpolation
import OldroydB.HookeanClassical
import OldroydB.ScalarBootstrap

/-! # Compatibility names for the proved Hookean, interpolation, and scalar results -/

public section

namespace OldroydB.Draft

open Set
open scoped ENNReal NNReal

/-- Equations (2.1) → (2.2). This is a map in one direction, not an inverse for `F ↦ FFᵀ`. -/
theorem hookean_reduction {T : ℝ} (hT : 0 < T) {u : ℝ → Vector} {F : ℝ → Tensor}
    {p : ℝ → Scalar} (h : HookeanClassicalOn (Ioc 0 T) u F p) :
    OldroydBClassicalOn (Ioc 0 T) 1 1 2 (-1) u (fun t ↦ hookeanPerturbation (F t)) p :=
  OldroydB.hookean_reduction hT h

/-- Interpolation immediately below (3.2), for any admissible profiles; no equation needed. -/
theorem energy_interpolation : ∃ C : ℝ≥0, 0 < C ∧
    ∀ (u : ℝ → Vector) (τ : ℝ → Tensor) (t : ℝ), 0 ≤ t →
      EnergyTimeMeasurable u τ t → energy0 u τ t < ⊤ → energy2 u τ t < ⊤ →
      energy1 u τ t ≤ (C : ℝ≥0∞) * energy0 u τ t ^ (1 / 2 : ℝ) *
        energy2 u τ t ^ (1 / 2 : ℝ) :=
  OldroydB.energy_interpolation

/-- Scalar finite-interval consequence of (4.1): the continuous energy cannot first reach
`2δ`. This does not construct or extend a PDE solution. -/
theorem bootstrap_4_2 {E : ℝ → ℝ} {T C δ : ℝ} (hT : 0 ≤ T) (hC : 0 < C) (hδ : 0 < δ)
    (hsmall : C * Real.sqrt (2 * δ) ≤ 1 / 4) (hstart : E 0 ≤ δ)
    (hcont : ContinuousOn E (Icc 0 T)) (hnonneg : ∀ t ∈ Icc 0 T, 0 ≤ E t)
    (hest : ∀ t ∈ Icc 0 T, E t ≤ δ + C * E t ^ (3 / 2 : ℝ)) :
    ∀ t ∈ Icc 0 T, E t < 2 * δ :=
  OldroydB.bootstrap_4_2 hT hC hδ hsmall hstart hcont hnonneg hest

end OldroydB.Draft
