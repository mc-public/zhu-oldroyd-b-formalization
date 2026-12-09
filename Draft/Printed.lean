module

public import OldroydB.SolutionClass

/-! # Editorial targets ONLY: a literal pointwise reading of the two printed conclusions

The abstract says “small smooth solutions”, whereas the numbered hypotheses specify only a
low-order Sobolev norm. If “classical” is read as pointwise on `t > 0` even for all those rough
data, the following are the resulting signatures. No active target uses them: in particular
no smoothing theorem for the stress or deformation is being assumed by `Draft.Global`.
These holes are a record of the question, not a route to discharging it.
-/

public section

namespace OldroydB.Draft.Printed

open Set
open scoped ENNReal NNReal

/-- Theorem 1.1 as printed, under a literal pointwise reading of “classical”. Review only. -/
theorem theorem_1_1 (μ μ₁ μ₂ b : ℝ) (hμ : 0 < μ) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hb : b ∈ Icc (-1 : ℝ) 1) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ (u₀ : Vector) (τ₀ : Tensor),
      InitialDivFree u₀ → InitialSymmetric τ₀ → dataSize u₀ τ₀ ≤ (ε : ℝ≥0∞) →
      UniquePhysical (OldroydBCauchy u₀ τ₀ (OldroydBClassical μ μ₁ μ₂ b)) := by
  sorry

/-- Corollary 2.1 under the same literal reading. Review only. -/
theorem corollary_2_1 : ∃ ε : ℝ≥0, 0 < ε ∧ ∀ (u₀ : Vector) (F₀ : Tensor),
    InitialDivFree u₀ → dataSize u₀ (fromIdentity F₀) ≤ (ε : ℝ≥0∞) →
    UniquePhysical (HookeanCauchy u₀ F₀ HookeanClassical) := by
  sorry

end OldroydB.Draft.Printed
