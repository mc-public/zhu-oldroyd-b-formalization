module

public import OldroydB.LerayKernel
import OldroydB.GradientWeak
import OldroydB.SchwartzTestDensity

/-! # The whole-space Leray multiplier annihilates `L²` gradients -/

public section

namespace OldroydB

open MeasureTheory
open scoped LineDeriv

/-- The Leray symbol annihilates an `L²` gradient. The scalar potential need only be `C¹`;
it need not be in `L²`, and no second classical derivative of it is used. -/
theorem projectedSpectrum_gradScalar_eq_zero (p : Scalar) (hp : ContDiff ℝ 1 p)
    (hgrad : VelocityL2 (gradScalar p)) :
    ∀ᵐ ξ ∂(volume : Measure X), projectedSpectrum (gradScalar p) ξ = 0 := by
  apply projectedSpectrum_eq_zero_of_cross
  have h (i j : I3) : ∀ᵐ ξ ∂(volume : Measure X),
      (ξ i : ℂ) * vectorSpectrum (gradScalar p) ξ j =
        (ξ j : ℂ) * vectorSpectrum (gradScalar p) ξ i := by
    apply fourier_cross_of_scalarDistribution_partials_eq i j (hgrad j) (hgrad i)
    exact tempered_eq_of_compact_tests (gradient_partials_on_compact p hp hgrad i j)
  exact Filter.eventually_all.mpr (fun i ↦ Filter.eventually_all.mpr (h i))

end OldroydB
