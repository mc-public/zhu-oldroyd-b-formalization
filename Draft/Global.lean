module

public import OldroydB.SolutionClass

/-! # Global Cauchy results: energy-class existence and persistence of smoothness

These are explicit working interpretations, not assertions that `H²` data acquire a spatial
classical derivative in the undiffused stress. `Draft.Printed` records the separate literal
pointwise reading for review. Neither version is a verified result.
-/

public section

namespace OldroydB.Draft

open Set
open scoped ENNReal NNReal

/-- Working version of Theorem 1.1. The threshold is chosen before the data. All small
energy data are admitted; only the additional pointwise-classical conclusion uses smoothness. -/
theorem theorem_1_1 (μ μ₁ μ₂ b : ℝ) (hμ : 0 < μ) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hb : b ∈ Icc (-1 : ℝ) 1) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ (u₀ : Vector) (τ₀ : Tensor),
      InitialDivFree u₀ → InitialSymmetric τ₀ → dataSize u₀ τ₀ ≤ (ε : ℝ≥0∞) →
      UniqueWithPersistence (OldroydBCauchy u₀ τ₀ (OldroydBDist μ μ₁ μ₂ b))
        (OldroydBClassical μ μ₁ μ₂ b) (SmoothEnergyData u₀ τ₀) := by
  sorry

/-- Working version of Corollary 2.1. The assumptions do not impose a determinant, a curl,
or a divergence condition on `F₀`. The unique physical pair is `(u,F)` and not `(u,FFᵀ)`. -/
theorem corollary_2_1 : ∃ ε : ℝ≥0, 0 < ε ∧ ∀ (u₀ : Vector) (F₀ : Tensor),
    InitialDivFree u₀ → dataSize u₀ (fromIdentity F₀) ≤ (ε : ℝ≥0∞) →
    UniqueWithPersistence (HookeanCauchy u₀ F₀ HookeanDist)
      HookeanClassical (SmoothEnergyData u₀ (fromIdentity F₀)) := by
  sorry

end OldroydB.Draft
