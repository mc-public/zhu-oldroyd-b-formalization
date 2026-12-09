module

public import OldroydB.Fields
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Zhu's Oldroyd–B and Hookean equations on ℝ³

The conventions of §2 are `[(∇u)]ᵢⱼ = ∂ⱼuᵢ` and `[(div T)]ᵢ = ∑ⱼ ∂ⱼTᵢⱼ`. Equations
(1.1)–(1.4) and (2.1) below act on pointwise representatives. Classical solutions have all
of the derivatives used, jointly continuous in time and space. Time derivatives on an interval
are taken within that interval; a positive-time solution puts no condition on negative times.

In contrast, `InitialDivFree` and `InitialSymmetric` are insensitive to null-set changes in
initial data. Neither equations on positive times nor a pointwise value assigned at zero is a
Sobolev initial trace. The latter belongs to the separate, energy-space solution statement.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators ContDiff Topology

namespace OldroydB

/-- Cartesian gradient of a scalar. -/
def gradScalar (p : Scalar) : Vector := fun x i ↦ dx i p x

/-- Jacobian in the convention of §2: the derivative index is the column. -/
def gradVelocity (u : Vector) : Tensor :=
  fun x ↦ Matrix.of fun i j ↦ dx j (fun y ↦ u y i) x

/-- Divergence of a velocity field. -/
def divVelocity (u : Vector) : Scalar := fun x ↦ ∑ i, gradVelocity u x i i

/-- Row-wise divergence, not the divergence of the transpose. -/
def divTensor (T : Tensor) : Vector := fun x i ↦ ∑ j, dx j (fun y ↦ T y i j) x

/-- Scalar Laplacian, the sum of the unmixed second derivatives. -/
def lapScalar (f : Scalar) : Scalar := fun x ↦ ∑ j, dx j (dx j f) x

/-- Componentwise velocity Laplacian. -/
def lapVelocity (u : Vector) : Vector := fun x i ↦ lapScalar (fun y ↦ u y i) x

/-- Transport of a scalar by `u`. -/
def advectScalar (u : Vector) (f : Scalar) : Scalar := fun x ↦ ∑ j, u x j * dx j f x

/-- Transport of a vector, component by component. -/
def advectVector (u v : Vector) : Vector := fun x i ↦ advectScalar u (fun y ↦ v y i) x

/-- Transport of a tensor, component by component. -/
def advectTensor (u : Vector) (T : Tensor) : Tensor :=
  fun x ↦ Matrix.of fun i j ↦ advectScalar u (fun y ↦ T y i j) x

/-- Symmetric part of a matrix, used with either a classical or a weak velocity gradient. -/
def symPart (A : M) : M := (1 / 2 : ℝ) • (A + A.transpose)

/-- Antisymmetric part in the order `A - Aᵀ` (1.4). -/
def skewPart (A : M) : M := (1 / 2 : ℝ) • (A - A.transpose)

/-- Bilinear form (1.3) for stress `τ` and gradient `A`; all products are matrix products. -/
def qMat (b : ℝ) (τ A : M) : M :=
  τ * skewPart A - skewPart A * τ + b • (symPart A * τ + τ * symPart A)

/-- Rate of strain `D(u) = (∇u + (∇u)ᵀ)/2`, equation (1.2). -/
def strain (u : Vector) : Tensor := fun x ↦ symPart (gradVelocity u x)

/-- Spin `Ω(u) = (∇u - (∇u)ᵀ)/2`, equation (1.4). -/
def spin (u : Vector) : Tensor := fun x ↦ skewPart (gradVelocity u x)

/-- The objective term evaluated at the classical gradient. -/
def objectiveQ (b : ℝ) (τ : Tensor) (u : Vector) : Tensor :=
  fun x ↦ qMat b (τ x) (gradVelocity u x)

/-- Hookean matrix product `FFᵀ`, not `FᵀF`. -/
def hookeanGram (F : M) : M := F * F.transpose

/-- The unshifted Hookean stress in (2.1). -/
def hookeanStress (F : Tensor) : Tensor := fun x ↦ hookeanGram (F x)

/-- The shifted Hookean stress `G = FFᵀ − I` used in (2.2). -/
def hookeanPerturbation (F : Tensor) : Tensor := fun x ↦ hookeanStress F x - (1 : M)

/-- Time derivative of a scalar component, within the time interval of the solution. -/
def dtOn (J : Set ℝ) (f : ℝ → Scalar) (t : ℝ) : Scalar :=
  fun x ↦ derivWithin (fun s ↦ f s x) J t

/-- Joint continuity on the spacetime cylinder `J × ℝ³`. -/
def SpacetimeContinuousOn (J : Set ℝ) (f : ℝ → Scalar) : Prop :=
  ContinuousOn (fun z : ℝ × X ↦ f z.1 z.2) {z : ℝ × X | z.1 ∈ J}

/-- One spatial derivative; regularity of the component and all first partials is joint in
`(t,x)`, not merely continuous on each fixed-time slice. -/
structure SpatialC1On (J : Set ℝ) (f : ℝ → Scalar) : Prop where
  continuous : SpacetimeContinuousOn J f
  differentiable : ∀ t ∈ J, Differentiable ℝ (f t)
  continuous_partial : ∀ j, SpacetimeContinuousOn J (fun t ↦ dx j (f t))

/-- Existence of the first time derivative and its joint spacetime continuity. -/
structure TimeDerivativeContinuousOn (J : Set ℝ) (f : ℝ → Scalar) : Prop where
  differentiable : ∀ t ∈ J, ∀ x, DifferentiableWithinAt ℝ (fun s ↦ f s x) J t
  continuous_partial : SpacetimeContinuousOn J (dtOn J f)

/-- Classical differentiability for either system: velocity `C^{1,2}`, tensor `C¹`,
pressure spatially `C¹`. No time derivative of pressure or mixed time-space derivative of
velocity is required. All indicated derivatives are continuous on the spacetime cylinder. -/
structure ClassicalRegularityOn (J : Set ℝ) (u : ℝ → Vector) (T : ℝ → Tensor)
    (p : ℝ → Scalar) : Prop where
  velocity_time : ∀ i, TimeDerivativeContinuousOn J (fun t x ↦ u t x i)
  velocity_space : ∀ i, SpatialC1On J (fun t x ↦ u t x i)
  velocity_second_space : ∀ i j, SpatialC1On J (fun t ↦ dx j (fun x ↦ u t x i))
  tensor_time : ∀ i j, TimeDerivativeContinuousOn J (fun t x ↦ T t x i j)
  tensor_space : ∀ i j, SpatialC1On J (fun t x ↦ T t x i j)
  pressure_space : SpatialC1On J p

/-- The three equations (1.1) on `J`, including the general damping term `aτ`.
The coefficient range and the lack of damping in Theorem 1.1 are separate from this formula. -/
structure OldroydBEquationsOn (J : Set ℝ) (μ a μ₁ μ₂ b : ℝ) (u : ℝ → Vector)
    (τ : ℝ → Tensor) (p : ℝ → Scalar) : Prop where
  momentum : ∀ t ∈ J, ∀ x i,
    dtOn J (fun s y ↦ u s y i) t x + advectVector (u t) (u t) x i - μ * lapVelocity (u t) x i +
      gradScalar (p t) x i = μ₁ * divTensor (τ t) x i
  constitutive : ∀ t ∈ J, ∀ x i j,
    dtOn J (fun s y ↦ τ s y i j) t x + advectTensor (u t) (τ t) x i j + a * τ t x i j +
      objectiveQ b (τ t) (u t) x i j = μ₂ * strain (u t) x i j
  incompressible : ∀ t ∈ J, ∀ x, divVelocity (u t) x = 0

/-- A classical solution of the **undamped** system on `J`; stress is symmetric pointwise. -/
structure OldroydBClassicalOn (J : Set ℝ) (μ μ₁ μ₂ b : ℝ) (u : ℝ → Vector)
    (τ : ℝ → Tensor) (p : ℝ → Scalar) : Prop where
  regularity : ClassicalRegularityOn J u τ p
  equations : OldroydBEquationsOn J μ 0 μ₁ μ₂ b u τ p
  symmetric : ∀ t ∈ J, ∀ x i j, τ t x i j = τ t x j i

/-- A global classical Oldroyd–B solution on `t > 0`, without imposing an initial trace. -/
abbrev OldroydBClassical := OldroydBClassicalOn (Set.Ioi 0)

/-- Hookean elasticity (2.1). In particular, the source of deformation is `(∇u)F` and the
momentum source is `div(FFᵀ)`. There are no restrictions on `div(Fᵀ)`, curl, or determinant. -/
structure HookeanEquationsOn (J : Set ℝ) (u : ℝ → Vector) (F : ℝ → Tensor)
    (p : ℝ → Scalar) : Prop where
  momentum : ∀ t ∈ J, ∀ x i,
    dtOn J (fun s y ↦ u s y i) t x + advectVector (u t) (u t) x i - lapVelocity (u t) x i +
      gradScalar (p t) x i = divTensor (hookeanStress (F t)) x i
  deformation : ∀ t ∈ J, ∀ x i j,
    dtOn J (fun s y ↦ F s y i j) t x + advectTensor (u t) (F t) x i j =
      (gradVelocity (u t) x * F t x) i j
  incompressible : ∀ t ∈ J, ∀ x, divVelocity (u t) x = 0

/-- A classical solution of the original `(u,F)` system on `J`, not merely its stress image. -/
structure HookeanClassicalOn (J : Set ℝ) (u : ℝ → Vector) (F : ℝ → Tensor)
    (p : ℝ → Scalar) : Prop where
  regularity : ClassicalRegularityOn J u F p
  equations : HookeanEquationsOn J u F p

/-- Positive-time global Hookean classical solution, without imposing an initial trace. -/
abbrev HookeanClassical := HookeanClassicalOn (Set.Ioi 0)

/-- Initial incompressibility in distributions: each component is locally integrable and
`∫ u₀ · ∇φ = 0` for every smooth compactly supported test function. No `fderiv` of a rough
initial datum is used. Integrability of the pairing is explicit since the integral is total. -/
def InitialDivFree (u₀ : Vector) : Prop :=
  (∀ i, LocallyIntegrable (fun x ↦ u₀ x i) volume) ∧
    ∀ φ : Scalar, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Integrable (advectScalar u₀ φ) volume ∧ (∫ x, advectScalar u₀ φ x) = 0

/-- Initial symmetry for a Sobolev representative, modulo spatial null sets. -/
def InitialSymmetric (τ₀ : Tensor) : Prop :=
  ∀ᵐ x ∂(volume : Measure X), ∀ i j, τ₀ x i j = τ₀ x j i

/-- Optional pointwise right trace for chosen representatives, distinct from a Hilbert-space
trace. It depends neither on a value assigned at `t = 0` nor on the negative-time extension. -/
def PointwiseInitialTrace {E : Type*} [TopologicalSpace E] (w : ℝ → X → E) (w₀ : X → E) : Prop :=
  ∀ x, Filter.Tendsto (fun t ↦ w t x) (𝓝[>] (0 : ℝ)) (𝓝 (w₀ x))

end OldroydB
