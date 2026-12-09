module

public import OldroydB.Energy
public import OldroydB.Model

/-! # Traces, uniqueness, and the domain of the a priori estimates

Only times `t ≥ 0` are physical. Initial data and Sobolev fields are equivalence classes modulo
spatial null sets. In particular, neither negative-time extensions nor the pressure gauge are
objects of the uniqueness assertion. No proof of a paper result is imported in this module.
-/

@[expose] public noncomputable section

namespace OldroydB

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- Perturbation of the deformation gradient, not the (usually non-`L²`) full field `F`. -/
def fromIdentity (F : Tensor) : Tensor := fun x ↦ F x - (1 : M)

/-- Strong time continuity in the actual data norm (`Ḣ⁻¹ ∩ H²`), on an interval. -/
def DataContinuousOn (J : Set ℝ) (u : ℝ → Vector) (A : ℝ → Tensor) : Prop :=
  ∀ s ∈ J, dataSize (u s) (A s) < ⊤ ∧
    Tendsto (fun t ↦ dataSize (u t - u s) (A t - A s)) (𝓝[J] s) (𝓝 0)

/-- Initial slices agree a.e. and their right limit is the data in the Hilbert norm.
For elasticity the tensor differences also equal the differences of the perturbations `F-I`. -/
def HasDataTrace (u : ℝ → Vector) (A : ℝ → Tensor) (u₀ : Vector) (A₀ : Tensor) : Prop :=
  u 0 =ᵐ[volume] u₀ ∧ A 0 =ᵐ[volume] A₀ ∧
    Tendsto (fun t ↦ dataSize (u t - u₀) (A t - A₀)) (𝓝[>] (0 : ℝ)) (𝓝 0)

/-- Local-in-time solution class. The tensor argument is `τ` or `F-I`. There is no uniform
small-energy bound in this predicate. Positive-time Sobolev equations are specified separately. -/
def EnergyPath (u : ℝ → Vector) (A : ℝ → Tensor) : Prop :=
  DataContinuousOn (Ici 0) u A ∧ ∀ T : ℝ, 0 < T →
    dissipationIntegral (fun t ↦ vectorSobolevSq 3 0 (u t)) T < ⊤

/-- Smooth finite-energy data: all integer-order spatial Sobolev norms are finite. There is
no smallness condition on the higher norms. This is used for *persistence*, not as a
hypothesis on the low-regularity existence target. -/
def SmoothEnergyData (u₀ : Vector) (A₀ : Tensor) : Prop :=
  ∀ k : ℕ, vectorSobolevSq k 0 u₀ < ⊤ ∧ tensorSobolevSq k 0 A₀ < ⊤

/-- Equality on physical times of both unknowns, not of arbitrary pressure representatives. -/
def SamePhysical (u v : ℝ → Vector) (A B : ℝ → Tensor) : Prop :=
  ∀ t : ℝ, 0 ≤ t → u t =ᵐ[volume] v t ∧ A t =ᵐ[volume] B t

abbrev SolutionPred := (ℝ → Vector) → (ℝ → Tensor) → (ℝ → Scalar) → Prop

/-- Existence of a triple and uniqueness only of its velocity and tensor. -/
def UniquePhysical (sol : SolutionPred) : Prop :=
  ∃ u A p, sol u A p ∧ ∀ v B q, sol v B q → SamePhysical u v A B

/-- In the smooth-data case ask for a classical witness, but still compare it to *all*
competitors in `sol`, not just the smooth ones. -/
def UniqueWithPersistence (sol classicalSol : SolutionPred) (smoothData : Prop) : Prop :=
  ∃ u A p, sol u A p ∧ (smoothData → classicalSol u A p) ∧
    ∀ v B q, sol v B q → SamePhysical u v A B

/-- Domain of §3: a regular solution on a *finite* interval at normalized coefficients,
with a genuine trace at zero and finite energies there and up to `T`. Finiteness is not a
numerical estimate, nor an assumption of global existence. -/
structure EnergyInterval (b T : ℝ) (u : ℝ → Vector) (τ : ℝ → Tensor) (p : ℝ → Scalar) : Prop where
  nonneg : 0 ≤ T
  solution : OldroydBClassicalOn (Ioc 0 T) 1 1 1 b u τ p
  continuousData : DataContinuousOn (Icc 0 T) u τ
  measurable : EnergyTimeMeasurable u τ T
  finiteBasic : energy0 u τ T < ⊤
  finiteWeighted : energy2 u τ T < ⊤

/-- The total energy in (4.1); `E₁` is controlled by interpolation, not added here. -/
def totalEnergy (u : ℝ → Vector) (τ : ℝ → Tensor) (t : ℝ) : ℝ≥0∞ :=
  energy0 u τ t + energy2 u τ t

end OldroydB
