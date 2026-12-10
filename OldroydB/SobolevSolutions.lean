module

public import OldroydB.Model

/-!
# Positive-time distributional equations for the Sobolev solution class

A rough stress or deformation gradient has no assumed pointwise derivatives. All differentiation
in the tests below is applied to smooth spacetime test functions; the gradient used in the
nonlinear source is a locally integrable matrix field characterized by integration by parts.
The conservative transport terms use incompressibility, which is required separately.

These are equation predicates only. Time traces, Sobolev bounds and uniqueness are not part
of their definitions. All conditions on representatives ignore negative times and `t = 0`.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators ContDiff

namespace OldroydB

abbrev Spacetime := ℝ × X
abbrev SpacetimeScalar := Spacetime → ℝ

/-- The open cylinder `(0,∞) × ℝ³`. -/
def positiveSpacetime : Set Spacetime := {z | 0 < z.1}

/-- Lebesgue volume on the product spacetime, restricted to the positive-time cylinder. -/
def positiveSpacetimeVolume : Measure Spacetime :=
  (volume : Measure Spacetime).restrict positiveSpacetime

/-- Scalar test functions `C_c^∞((0,∞) × ℝ³)`, represented by their zero extensions. Compact
support **inside** the cylinder excludes boundary terms at time zero. -/
def IsPositiveTest (φ : SpacetimeScalar) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ positiveSpacetime

/-- A jointly measurable (up to null sets), locally integrable spacetime representative. No
integrability up to the boundary `t = 0` or at spatial infinity is imposed here. -/
def PositiveLocalL1 (f : SpacetimeScalar) : Prop :=
  AEStronglyMeasurable f positiveSpacetimeVolume ∧ LocallyIntegrableOn f positiveSpacetime volume

/-- A tested identity explicitly asks for integrability, not just equality to a totalized
Bochner integral. Every component equation below uses this predicate. -/
def ZeroPairing (f : SpacetimeScalar) : Prop :=
  Integrable f positiveSpacetimeVolume ∧ (∫ z, f z ∂positiveSpacetimeVolume) = 0

/-- Time derivative of a smooth test function, at fixed spatial coordinate. -/
def testDt (φ : SpacetimeScalar) (z : Spacetime) : ℝ := deriv (fun t ↦ φ (t, z.2)) z.1

/-- Spatial partial of a smooth spacetime test function. -/
def testDx (j : I3) (φ : SpacetimeScalar) (z : Spacetime) : ℝ :=
  dx j (fun x ↦ φ (z.1, x)) z.2

/-- The spatial, not spacetime, Laplacian of a test function. -/
def testLap (φ : SpacetimeScalar) (z : Spacetime) : ℝ := lapScalar (fun x ↦ φ (z.1, x)) z.2

/-- The material derivative `∂ₜφ + u · ∇φ` of the *test*. No derivative of `u` is taken. -/
def testMaterial (u : ℝ → Vector) (φ : SpacetimeScalar) (z : Spacetime) : ℝ :=
  testDt φ z + ∑ j, u z.1 z.2 j * testDx j φ z

/-- `Aᵢⱼ = ∂ⱼuᵢ` as distributions on the open cylinder. -/
structure WeakVelocityGradient (u : ℝ → Vector) (A : ℝ → Tensor) : Prop where
  velocity_loc : ∀ i, PositiveLocalL1 (fun z ↦ u z.1 z.2 i)
  gradient_loc : ∀ i j, PositiveLocalL1 (fun z ↦ A z.1 z.2 i j)
  by_parts : ∀ (i j : I3) (φ : SpacetimeScalar), IsPositiveTest φ →
    ZeroPairing (fun z ↦ A z.1 z.2 i j * φ z + u z.1 z.2 i * testDx j φ z)

/-- Incompressibility on spacetime tests: the distributional spatial divergence vanishes. -/
def SpacetimeDivFree (u : ℝ → Vector) : Prop :=
  ∀ φ : SpacetimeScalar, IsPositiveTest φ →
    ZeroPairing (fun z ↦ ∑ j, u z.1 z.2 j * testDx j φ z)

/-- Conservative momentum balance with viscosity `μ` and stress source `κ div S`.
The viscous term has a minus sign on `Δφ` after *two* integrations by parts. -/
structure ConservativeMomentum (μ κ : ℝ) (u : ℝ → Vector) (S : ℝ → Tensor)
    (p : ℝ → Scalar) : Prop where
  pressure_loc : PositiveLocalL1 (fun z ↦ p z.1 z.2)
  stress_loc : ∀ i j, PositiveLocalL1 (fun z ↦ S z.1 z.2 i j)
  convection_loc : ∀ i j, PositiveLocalL1 (fun z ↦ u z.1 z.2 i * u z.1 z.2 j)
  tested : ∀ (i : I3) (φ : SpacetimeScalar), IsPositiveTest φ →
    ZeroPairing (fun z ↦
      -(u z.1 z.2 i) * testMaterial u φ z - μ * u z.1 z.2 i * testLap φ z -
        p z.1 z.2 * testDx i φ z + κ * ∑ j, S z.1 z.2 i j * testDx j φ z)

/-- Tensor transport with a nondifferential term `R` **on the left** of the equation:
`∂ₜT + div(u T) + R = 0`. Both transported flux and source are locally integrable. -/
structure ConservativeTensorTransport (u : ℝ → Vector) (T R : ℝ → Tensor) : Prop where
  tensor_loc : ∀ i j, PositiveLocalL1 (fun z ↦ T z.1 z.2 i j)
  flux_loc : ∀ i j k, PositiveLocalL1 (fun z ↦ T z.1 z.2 i j * u z.1 z.2 k)
  source_loc : ∀ i j, PositiveLocalL1 (fun z ↦ R z.1 z.2 i j)
  tested : ∀ (i j : I3) (φ : SpacetimeScalar), IsPositiveTest φ →
    ZeroPairing (fun z ↦ -(T z.1 z.2 i j) * testMaterial u φ z + R z.1 z.2 i j * φ z)

/-- The positive-time distributional form of the undamped system (1.1). Symmetry is imposed
on spacetime representatives almost everywhere, not just on their initial data. -/
structure OldroydBDist (μ μ₁ μ₂ b : ℝ) (u : ℝ → Vector) (τ : ℝ → Tensor)
    (p : ℝ → Scalar) : Prop where
  momentum : ConservativeMomentum μ μ₁ u τ p
  constitutive : ∃ A : ℝ → Tensor, WeakVelocityGradient u A ∧
    ConservativeTensorTransport u τ (fun t x ↦ qMat b (τ t x) (A t x) - μ₂ • symPart (A t x))
  incompressible : SpacetimeDivFree u
  symmetric : ∀ᵐ z ∂positiveSpacetimeVolume, ∀ i j, τ z.1 z.2 i j = τ z.1 z.2 j i

/-- The positive-time distributional form of Hookean elasticity (2.1), in the original
variables `(u,F)`. On moving `(∇u)F` to the left of the transport equation its sign is minus. -/
structure HookeanDist (u : ℝ → Vector) (F : ℝ → Tensor) (p : ℝ → Scalar) : Prop where
  momentum : ConservativeMomentum 1 1 u (fun t ↦ hookeanStress (F t)) p
  deformation : ∃ A : ℝ → Tensor, WeakVelocityGradient u A ∧
    ConservativeTensorTransport u F (fun t x ↦ -(A t x * F t x))
  incompressible : SpacetimeDivFree u

end OldroydB
