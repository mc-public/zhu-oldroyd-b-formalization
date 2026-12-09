module

public import OldroydB.Energy
public import OldroydB.Model

/-!
# The whole-space Leray projection and the two contractions in Zhu's Proposition 3.1

Only the intermediate field `w = P div τ` is differentiated after projection. We characterize
`w` by an `L²` Fourier identity and impose classical differentiability on the chosen spatial
representative. All four outer projections can then be compared on the Fourier side.
-/

@[expose] public noncomputable section

namespace OldroydB

open MeasureTheory
open scoped BigOperators ContDiff

/-- Spectrum of the whole-space Leray projection of an `L²` vector field. `VelocityL2 f` is
required in every use below. Entrywise the multiplier is the formula of the upstream lemma
`TauCeti.PDE.lerayMatrixSymbol_eq_ofReal` at dimension three; no PaperLib import is needed. -/
def projectedSpectrum (f : Vector) (ξ : X) : I3 → ℂ := leraySymbol ξ (vectorSpectrum f ξ)

/-- `w` is a spatial representative of `P f`. Both inputs to `vectorSpectrum` are in `L²`, so
this relation never uses a placeholder Fourier value. Consequently `f - w` is the longitudinal
part `∇Δ⁻¹ div f`, whose symbol away from zero is `ξ (ξ · f̂) / ‖ξ‖²`. -/
def IsLerayProjection (f w : Vector) : Prop :=
  VelocityL2 f ∧ VelocityL2 w ∧
    ∀ᵐ ξ ∂(volume : Measure X), vectorSpectrum w ξ = projectedSpectrum f ξ

/-- The `i`-th component of Zhu's first contraction is `∑ⱼₖ ∂ⱼuₖ ∂ₖτᵢⱼ`. -/
def gradientStressContraction (u : Vector) (τ : Tensor) : Vector :=
  fun x i ↦ ∑ j : I3, ∑ k : I3, dx j (fun y ↦ u y k) x * dx k (fun y ↦ τ y i j) x

/-- Zhu's second contraction, `∑ₖ ∂ᵢuₖ qₖ`, with `q = div τ - w = ∇Δ⁻¹ div div τ` in the
commutator. The derivative is in the **output** direction `i`, not in the summed direction `k`. -/
def gradientLongitudinalContraction (u q : Vector) : Vector :=
  fun x i ↦ ∑ k : I3, dx i (fun y ↦ u y k) x * q x k

/-- Classical and `L²` domain of Proposition 3.1. Only the fields to which `P` is applied and
its representative `w` must be in `L²`. In particular we require neither `u` nor `τ` themselves
to be in `L²`, no `L²` potential for the longitudinal part, no `div u = 0`, and no symmetry. -/
structure CommutatorDomain (u : Vector) (τ : Tensor) (w : Vector) : Prop where
  velocity_c1 : ∀ i : I3, ContDiff ℝ 1 (fun x ↦ u x i)
  stress_c2 : ∀ i j : I3, ContDiff ℝ 2 (fun x ↦ τ x i j)
  projected_c1 : ∀ i : I3, ContDiff ℝ 1 (fun x ↦ w x i)
  projected_div : IsLerayProjection (divTensor τ) w
  div_transport_l2 : VelocityL2 (divTensor (advectTensor u τ))
  transport_projected_l2 : VelocityL2 (advectVector u w)
  stress_contraction_l2 : VelocityL2 (gradientStressContraction u τ)
  longitudinal_contraction_l2 : VelocityL2 (gradientLongitudinalContraction u (divTensor τ - w))

end OldroydB
