module

public import OldroydB.Commutator
import OldroydB.ProjectedCommutator

/-! # Draft of Zhu (JFA 2018), Proposition 3.1, pp. 2045–2046 -/

public section

namespace OldroydB.Draft

open MeasureTheory

/-- Proposition 3.1 as an equality of the spectra of four whole-space Leray projections.
Here `w` is the classical representative of `P div τ` supplied by `h.projected_div`; the
longitudinal field `divTensor τ - w` is `∇Δ⁻¹ div div τ`. Each outer `P` acts separately. -/
theorem prop_3_1 (u : Vector) (τ : Tensor) (w : Vector) (h : CommutatorDomain u τ w) :
    ∀ᵐ ξ ∂(volume : Measure X),
      projectedSpectrum (divTensor (advectTensor u τ)) ξ =
        projectedSpectrum (advectVector u w) ξ +
          projectedSpectrum (gradientStressContraction u τ) ξ -
          projectedSpectrum (gradientLongitudinalContraction u (divTensor τ - w)) ξ :=
  OldroydB.prop_3_1 u τ w h

end OldroydB.Draft
