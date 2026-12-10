module

public import OldroydB.Model
public import Mathlib.Algebra.GroupWithZero.Invertible
public import Mathlib.Analysis.Calculus.Deriv.CompMul
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Data.Matrix.Mul

/-!
# X01: positive-coefficient scaling of the Oldroyd–B system

For `μ, μ₁, μ₂ > 0` put `γ = √(μ₁μ₂)`, `β = γ/μ` and `α = γ²/μ`. The map
`(t,x) ↦ (αt, βx)` together with the amplitude factors `γ`, `μ₂`, `γ²` turns a solution of
the unit-coefficient system into a solution of the original system with coefficients
`μ`, `μ₁`, `μ₂`; the parameter `b` is unchanged. The two identities `α = γβ` and
`α = μβ²` are what make the momentum equation homogeneous.

This file records the parameter identities, the differential chain rules for the scaling
map, the scaling of each differential operator, and the resulting transfer of the pointwise
equations. Norm transfer and the Sobolev/weak-solution bridges are separate nodes.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators ContDiff Topology Pointwise

namespace OldroydB

/-! ## 1. The scaling parameters -/

/-- `γ = √(μ₁ μ₂)`, the velocity amplitude. -/
def scaleGamma (μ₁ μ₂ : ℝ) : ℝ := Real.sqrt (μ₁ * μ₂)

/-- `β = γ / μ`, the spatial frequency factor. -/
def scaleBeta (μ γ : ℝ) : ℝ := γ / μ

/-- `α = γ² / μ`, the time frequency factor. -/
def scaleAlpha (μ γ : ℝ) : ℝ := γ ^ 2 / μ

/-- `γ` is positive for positive coefficients. -/
theorem scale_gamma_pos {μ₁ μ₂ : ℝ} (h₁ : 0 < μ₁) (h₂ : 0 < μ₂) :
    0 < scaleGamma μ₁ μ₂ :=
  Real.sqrt_pos.2 (mul_pos h₁ h₂)

/-- `γ² = μ₁ μ₂`. -/
theorem scale_gamma_sq {μ₁ μ₂ : ℝ} (h₁ : 0 ≤ μ₁) (h₂ : 0 ≤ μ₂) :
    scaleGamma μ₁ μ₂ ^ 2 = μ₁ * μ₂ := by
  rw [scaleGamma, Real.sq_sqrt (mul_nonneg h₁ h₂)]

/-- `β` is positive for positive coefficients. -/
theorem scale_beta_pos {μ γ : ℝ} (hμ : 0 < μ) (hγ : 0 < γ) :
    0 < scaleBeta μ γ :=
  div_pos hγ hμ

/-- `α` is positive for positive coefficients. -/
theorem scale_alpha_pos {μ γ : ℝ} (hμ : 0 < μ) (hγ : 0 < γ) :
    0 < scaleAlpha μ γ :=
  div_pos (pow_pos hγ 2) hμ

/-- The canonical spatial factor is positive for positive coefficients. -/
theorem scale_beta_pos_of_pos {μ μ₁ μ₂ : ℝ} (hμ : 0 < μ) (h₁ : 0 < μ₁)
    (h₂ : 0 < μ₂) : 0 < scaleBeta μ (scaleGamma μ₁ μ₂) :=
  scale_beta_pos hμ (scale_gamma_pos h₁ h₂)

/-- The canonical time factor is positive for positive coefficients. -/
theorem scale_alpha_pos_of_pos {μ μ₁ μ₂ : ℝ} (hμ : 0 < μ) (h₁ : 0 < μ₁)
    (h₂ : 0 < μ₂) : 0 < scaleAlpha μ (scaleGamma μ₁ μ₂) :=
  scale_alpha_pos hμ (scale_gamma_pos h₁ h₂)

/-- The time factor is the product of `γ` and `β`: `α = γβ`. -/
theorem scale_alpha_eq_gamma_mul_beta {μ γ : ℝ} (hμ : μ ≠ 0) :
    scaleAlpha μ γ = γ * scaleBeta μ γ := by
  rw [scaleAlpha, scaleBeta]
  field_simp

/-- The time factor also equals `μβ²`. -/
theorem scale_alpha_eq_mu_mul_beta_sq {μ γ : ℝ} (hμ : μ ≠ 0) :
    scaleAlpha μ γ = μ * scaleBeta μ γ ^ 2 := by
  rw [scaleAlpha, scaleBeta]
  field_simp

/-- `β² = μ₁μ₂ / μ²` for the canonical choice `γ = √(μ₁μ₂)`. -/
theorem scale_beta_sq {μ μ₁ μ₂ : ℝ} (h₁ : 0 ≤ μ₁) (h₂ : 0 ≤ μ₂) :
    scaleBeta μ (scaleGamma μ₁ μ₂) ^ 2 = μ₁ * μ₂ / μ ^ 2 := by
  rw [scaleBeta, div_pow, scale_gamma_sq h₁ h₂]

/-- The common scaled momentum coefficient: `γα = γ²β`. -/
theorem gamma_mul_alpha_eq_gamma_sq_mul_beta {μ γ : ℝ} (hμ : μ ≠ 0) :
    γ * scaleAlpha μ γ = γ ^ 2 * scaleBeta μ γ := by
  rw [scale_alpha_eq_gamma_mul_beta hμ]
  ring

/-- The common scaled damping coefficient: `γα = μγβ²`. -/
theorem gamma_mul_alpha_eq_mu_mul_gamma_mul_beta_sq {μ γ : ℝ} (hμ : μ ≠ 0) :
    γ * scaleAlpha μ γ = μ * γ * scaleBeta μ γ ^ 2 := by
  rw [scale_alpha_eq_mu_mul_beta_sq hμ]
  ring

/-- The scaled momentum source coefficient: `γα = μ₁μ₂β`. -/
theorem gamma_mul_alpha_eq_mu1_mul_mu2_mul_beta {μ μ₁ μ₂ : ℝ} (h₁ : 0 ≤ μ₁)
    (h₂ : 0 ≤ μ₂) (hμ : μ ≠ 0) :
    scaleGamma μ₁ μ₂ * scaleAlpha μ (scaleGamma μ₁ μ₂) =
      μ₁ * μ₂ * scaleBeta μ (scaleGamma μ₁ μ₂) := by
  rw [gamma_mul_alpha_eq_gamma_sq_mul_beta hμ, scale_gamma_sq h₁ h₂]

/-! ## 2. Inverse scaling parameters -/

/-- Reciprocal of the velocity amplitude, with squared value `(μ₁μ₂)⁻¹`. -/
theorem scale_gamma_inv_sq {μ₁ μ₂ : ℝ} (h₁ : 0 < μ₁) (h₂ : 0 < μ₂) :
    (scaleGamma μ₁ μ₂)⁻¹ ^ 2 = (μ₁ * μ₂)⁻¹ := by
  rw [inv_pow, scale_gamma_sq (le_of_lt h₁) (le_of_lt h₂)]

/-- The reciprocal velocity amplitude is positive. -/
theorem scale_gamma_inv_pos {μ₁ μ₂ : ℝ} (h₁ : 0 < μ₁) (h₂ : 0 < μ₂) :
    0 < (scaleGamma μ₁ μ₂)⁻¹ :=
  inv_pos.2 (scale_gamma_pos h₁ h₂)

/-- The reciprocal time factor is the product of the reciprocal amplitudes:
`α⁻¹ = γ⁻¹ β⁻¹`. -/
theorem scale_alpha_inv_eq_gamma_inv_mul_beta_inv {μ γ : ℝ} (hμ : μ ≠ 0) :
    (scaleAlpha μ γ)⁻¹ = γ⁻¹ * (scaleBeta μ γ)⁻¹ := by
  rw [scale_alpha_eq_gamma_mul_beta hμ, mul_inv]

/-- The reciprocal time factor also equals `μ⁻¹ (β⁻¹)²`. -/
theorem scale_alpha_inv_eq_mu_inv_mul_beta_inv_sq {μ γ : ℝ} (hμ : μ ≠ 0) :
    (scaleAlpha μ γ)⁻¹ = μ⁻¹ * (scaleBeta μ γ)⁻¹ ^ 2 := by
  rw [scale_alpha_eq_mu_mul_beta_sq hμ, mul_inv, inv_pow]

/-- The reciprocal spatial factor is positive for positive coefficients. -/
theorem scale_beta_inv_pos {μ γ : ℝ} (hμ : 0 < μ) (hγ : 0 < γ) :
    0 < (scaleBeta μ γ)⁻¹ :=
  inv_pos.2 (scale_beta_pos hμ hγ)

/-- The reciprocal time factor is positive for positive coefficients. -/
theorem scale_alpha_inv_pos {μ γ : ℝ} (hμ : 0 < μ) (hγ : 0 < γ) :
    0 < (scaleAlpha μ γ)⁻¹ :=
  inv_pos.2 (scale_alpha_pos hμ hγ)

/-- The canonical reciprocal time factor is positive for positive coefficients. -/
theorem scale_alpha_inv_pos_of_pos {μ μ₁ μ₂ : ℝ} (hμ : 0 < μ) (h₁ : 0 < μ₁)
    (h₂ : 0 < μ₂) : 0 < (scaleAlpha μ (scaleGamma μ₁ μ₂))⁻¹ :=
  inv_pos.2 (scale_alpha_pos_of_pos hμ h₁ h₂)

/-! ## 3. The scaled time interval -/

/-- The time interval on which the scaled solution is defined. -/
def timeScale (α : ℝ) (J : Set ℝ) : Set ℝ := {t | α * t ∈ J}

@[simp]
theorem mem_time_scale {α t : ℝ} {J : Set ℝ} : t ∈ timeScale α J ↔ α * t ∈ J :=
  Iff.rfl

/-- A nonzero time factor identifies the rescaled interval. -/
theorem smul_time_scale {α : ℝ} (hα : α ≠ 0) (J : Set ℝ) :
    α • timeScale α J = J := by
  ext t
  constructor
  · rintro ⟨s, hs, rfl⟩
    simpa using hs
  · intro ht
    refine ⟨α⁻¹ * t, ?_, ?_⟩
    · simpa [← mul_assoc, mul_inv_cancel₀ hα, one_mul] using ht
    · show α * (α⁻¹ * t) = t
      rw [← mul_assoc, mul_inv_cancel₀ hα, one_mul]

/-! ## 4. Differential chain rules for the scaling map -/

/-- A scalar multiple has the scaled partial derivative. -/
theorem dx_const_mul (i : I3) (c : ℝ) (f : Scalar) :
    dx i (fun x => c * f x) = fun x => c * dx i f x := by
  funext x
  by_cases hc : c = 0
  · subst hc
    simp [dx]
  · let : Invertible c := invertibleOfNonzero hc
    have hfun : (fun y => c * f y) = c • f := by
      funext y
      exact (smul_eq_mul c (f y)).symm
    rw [hfun]
    simp only [dx, fderiv_const_smul_of_invertible, smul_apply, smul_eq_mul]

/-- The partial derivative of a spatially rescaled scalar field. -/
theorem dx_comp_smul (i : I3) (c : ℝ) (f : Scalar) :
    dx i (fun x => f (c • x)) = fun x => c * dx i f (c • x) := by
  funext x
  simp only [dx, fderiv_comp_smul, smul_apply, smul_eq_mul]

/-- A spatial rescaling and a constant factor compose in the partial derivative. -/
theorem dx_scale_scalar (i : I3) (β c : ℝ) (f : Scalar) :
    dx i (fun x => c * f (β • x)) = fun x => c * β * dx i f (β • x) := by
  have h : dx i (fun x => c * f (β • x)) =
      fun x => c * dx i (fun y => f (β • y)) x :=
    dx_const_mul i c (fun y => f (β • y))
  rw [h, dx_comp_smul]
  funext x
  ring

/-- Two partial derivatives of a rescaled field pick up `β²`. -/
theorem dx_dx_scale_scalar (j : I3) (β c : ℝ) (f : Scalar) :
    dx j (dx j (fun x => c * f (β • x))) =
      fun x => c * β ^ 2 * dx j (dx j f) (β • x) := by
  rw [dx_scale_scalar j β c f]
  rw [show (fun x => c * β * dx j f (β • x)) =
      fun x => (c * β) * (fun y => dx j f y) (β • x) from by funext x; rfl]
  rw [dx_scale_scalar j β (c * β) (fun y => dx j f y)]
  funext x
  ring

/-- The scalar Laplacian of a rescaled field picks up `β²`. -/
theorem lap_scalar_scale (β c : ℝ) (f : Scalar) :
    lapScalar (fun x => c * f (β • x)) = fun x => c * β ^ 2 * lapScalar f (β • x) := by
  funext x
  simp only [lapScalar, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact congrFun (dx_dx_scale_scalar j β c f) x

/-- The time derivative under `t ↦ αt`, a spatial rescaling and a constant factor. -/
theorem dtOn_scale (J : Set ℝ) (α β c : ℝ) (hα : α ≠ 0) (f : ℝ → Scalar)
    (t : ℝ) (x : X) :
    dtOn (timeScale α J) (fun s y => c * f (α * s) (β • y)) t x =
      c * α * dtOn J f (α * t) (β • x) := by
  have hset : α • timeScale α J = J := smul_time_scale hα J
  simp only [dtOn]
  rw [derivWithin_const_mul_field (v := fun s => f (α * s) (β • x)) c]
  rw [derivWithin_comp_mul_left α (fun σ => f σ (β • x)) (timeScale α J) t, hset]
  simp only [smul_eq_mul]
  ring

/-! ## 5. Scaling of the differential operators -/

/-- The symmetric part is linear over the scalars. -/
theorem sym_part_smul (c : ℝ) (A : M) : symPart (c • A) = c • symPart A := by
  simp only [symPart, Matrix.transpose_smul, ← smul_add, smul_smul]
  rw [mul_comm]

/-- The antisymmetric part is linear over the scalars. -/
theorem skew_part_smul (c : ℝ) (A : M) : skewPart (c • A) = c • skewPart A := by
  simp only [skewPart, Matrix.transpose_smul, ← smul_sub, smul_smul]
  rw [mul_comm]

/-- The scalar gradient scales by `cβ`. -/
theorem grad_scalar_scale (β c : ℝ) (f : Scalar) :
    gradScalar (fun x => c * f (β • x)) = fun x => (c * β) • gradScalar f (β • x) := by
  funext x i
  simp only [gradScalar, Pi.smul_apply, smul_eq_mul, dx_scale_scalar]

/-- The partial derivative of a spatially rescaled component, at a point. -/
theorem dx_scale_scalar_apply (i : I3) (β c : ℝ) (f : Scalar) (x : X) :
    dx i (fun y => c * f (β • y)) x = c * β * dx i f (β • x) :=
  congrFun (dx_scale_scalar i β c f) x

/-- The velocity gradient scales by `cβ`. -/
theorem grad_velocity_scale (β c : ℝ) (V : Vector) :
    gradVelocity (fun x => c • V (β • x)) =
      fun x => (c * β) • gradVelocity V (β • x) := by
  funext x i j
  simp only [gradVelocity, Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  exact congrFun (dx_scale_scalar j β c (fun z => V z i)) x

/-- The velocity divergence scales by `cβ`. -/
theorem div_velocity_scale (β c : ℝ) (V : Vector) :
    divVelocity (fun x => c • V (β • x)) = fun x => c * β * divVelocity V (β • x) := by
  funext x
  simp only [divVelocity, gradVelocity, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact congrFun (dx_scale_scalar i β c (fun z => V z i)) x

/-- The tensor divergence scales by `cβ`. -/
theorem div_tensor_scale (β c : ℝ) (T : Tensor) :
    divTensor (fun x => c • T (β • x)) = fun x => (c * β) • divTensor T (β • x) := by
  funext x i
  simp only [divTensor, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact congrFun (dx_scale_scalar j β c (fun z => T z i j)) x

/-- The velocity Laplacian scales by `cβ²`. -/
theorem lap_velocity_scale (β c : ℝ) (V : Vector) :
    lapVelocity (fun x => c • V (β • x)) =
      fun x => (c * β ^ 2) • lapVelocity V (β • x) := by
  funext x i
  simp only [lapVelocity, Pi.smul_apply, smul_eq_mul]
  exact congrFun (lap_scalar_scale β c (fun z => V z i)) x

/-- The scalar transport scales by `c₁c₂β`. -/
theorem advect_scalar_scale (β c₁ c₂ : ℝ) (U : Vector) (f : Scalar) :
    advectScalar (fun x => c₁ • U (β • x)) (fun x => c₂ * f (β • x)) =
      fun x => c₁ * c₂ * β * advectScalar U f (β • x) := by
  funext x
  simp only [advectScalar, Pi.smul_apply, smul_eq_mul, dx_scale_scalar]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The vector transport scales by `c₁c₂β`. -/
theorem advect_vector_scale (β c₁ c₂ : ℝ) (U V : Vector) :
    advectVector (fun x => c₁ • U (β • x)) (fun x => c₂ • V (β • x)) =
      fun x => (c₁ * c₂ * β) • advectVector U V (β • x) := by
  funext x i
  simp only [advectVector, advectScalar, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [show dx j (fun y => c₂ * V (β • y) i) x =
      c₂ * β * dx j (fun y => V y i) (β • x) from
    congrFun (dx_scale_scalar j β c₂ (fun z => V z i)) x]
  ring

/-- The tensor transport scales by `c₁c₂β`. -/
theorem advect_tensor_scale (β c₁ c₂ : ℝ) (U : Vector) (T : Tensor) :
    advectTensor (fun x => c₁ • U (β • x)) (fun x => c₂ • T (β • x)) =
      fun x => (c₁ * c₂ * β) • advectTensor U T (β • x) := by
  funext x i j
  simp only [advectTensor, advectScalar, Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply,
    smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [show dx k (fun y => c₂ * T (β • y) i j) x =
      c₂ * β * dx k (fun y => T y i j) (β • x) from
    congrFun (dx_scale_scalar k β c₂ (fun z => T z i j)) x]
  ring

/-- The strain rate scales by `cβ`. -/
theorem strain_scale (β c : ℝ) (V : Vector) :
    strain (fun x => c • V (β • x)) = fun x => (c * β) • strain V (β • x) := by
  funext x
  simp only [strain]
  rw [grad_velocity_scale]
  exact sym_part_smul (c * β) (gradVelocity V (β • x))

/-- `qMat` is linear in its first matrix argument. -/
theorem q_mat_smul_left (b c : ℝ) (τ A : M) :
    qMat b (c • τ) A = c • qMat b τ A := by
  simp only [qMat, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_add, smul_smul]
  rw [mul_comm b c]

/-- `qMat` is linear in its second matrix argument. -/
theorem q_mat_smul_right (b c : ℝ) (τ A : M) :
    qMat b τ (c • A) = c • qMat b τ A := by
  simp only [qMat, skew_part_smul, sym_part_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_sub, smul_add, smul_smul]
  rw [mul_comm b c]

/-- `qMat` is bilinear in its two matrix arguments. -/
theorem q_mat_scale (b c₁ c₂ : ℝ) (τ A : M) :
    qMat b (c₁ • τ) (c₂ • A) = (c₁ * c₂) • qMat b τ A := by
  rw [q_mat_smul_left, q_mat_smul_right, smul_smul]

/-- The objective term scales by `c₁c₂β`. -/
theorem objective_q_scale (b β c₁ c₂ : ℝ) (T : Tensor) (V : Vector) :
    objectiveQ b (fun x => c₁ • T (β • x)) (fun x => c₂ • V (β • x)) =
      fun x => (c₁ * c₂ * β) • objectiveQ b T V (β • x) := by
  funext x
  simp only [objectiveQ]
  rw [grad_velocity_scale, q_mat_scale, mul_assoc]

/-! ## 6. The scaled solution -/

/-- The scaled velocity field `u(t,x) = γ v(αt, βx)`. -/
def scaledVelocity (α β γ : ℝ) (v : ℝ → Vector) : ℝ → Vector :=
  fun t x => γ • v (α * t) (β • x)

/-- The scaled stress field `τ(t,x) = c S(αt, βx)`; the original system takes `c = μ₂`. -/
def scaledStress (α β c : ℝ) (S : ℝ → Tensor) : ℝ → Tensor :=
  fun t x => c • S (α * t) (β • x)

/-- The scaled pressure field `p(t,x) = γ² π(αt, βx)`. -/
def scaledPressure (α β γ : ℝ) (π : ℝ → Scalar) : ℝ → Scalar :=
  fun t x => γ ^ 2 * π (α * t) (β • x)

/-! ## 7. Composition and inverse of the scaling -/

/-- The unit scaling leaves a velocity field unchanged. -/
@[simp]
theorem scaledVelocity_one (v : ℝ → Vector) : scaledVelocity 1 1 1 v = v := by
  funext t x
  simp only [scaledVelocity, one_mul, one_smul]

/-- The unit scaling leaves a stress field unchanged. -/
@[simp]
theorem scaledStress_one (S : ℝ → Tensor) : scaledStress 1 1 1 S = S := by
  funext t x
  simp only [scaledStress, one_mul, one_smul]

/-- The unit scaling leaves a pressure field unchanged. -/
@[simp]
theorem scaledPressure_one (π : ℝ → Scalar) : scaledPressure 1 1 1 π = π := by
  funext t x
  simp only [scaledPressure, one_pow, one_mul, one_smul]

/-- Scaling a velocity field twice composes the parameters. -/
theorem scaledVelocity_comp (a₁ b₁ g₁ a₂ b₂ g₂ : ℝ) (v : ℝ → Vector) :
    scaledVelocity a₁ b₁ g₁ (scaledVelocity a₂ b₂ g₂ v) =
      scaledVelocity (a₂ * a₁) (b₂ * b₁) (g₂ * g₁) v := by
  funext t x
  simp only [scaledVelocity]
  rw [smul_smul, ← mul_assoc, smul_smul, mul_comm g₁ g₂]

/-- Scaling a stress field twice composes the parameters. -/
theorem scaledStress_comp (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) (S : ℝ → Tensor) :
    scaledStress a₁ b₁ c₁ (scaledStress a₂ b₂ c₂ S) =
      scaledStress (a₂ * a₁) (b₂ * b₁) (c₂ * c₁) S := by
  funext t x
  simp only [scaledStress]
  rw [smul_smul, ← mul_assoc, smul_smul, mul_comm c₁ c₂]

/-- Scaling a pressure field twice composes the parameters. -/
theorem scaledPressure_comp (a₁ b₁ g₁ a₂ b₂ g₂ : ℝ) (π : ℝ → Scalar) :
    scaledPressure a₁ b₁ g₁ (scaledPressure a₂ b₂ g₂ π) =
      scaledPressure (a₂ * a₁) (b₂ * b₁) (g₂ * g₁) π := by
  funext t x
  simp only [scaledPressure]
  rw [← mul_assoc, smul_smul]
  ring_nf

/-- The inverse scaling recovers the velocity field. -/
theorem scaledVelocity_inv {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (v : ℝ → Vector) : scaledVelocity a⁻¹ b⁻¹ c⁻¹ (scaledVelocity a b c v) = v := by
  rw [scaledVelocity_comp]
  simp only [mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, mul_inv_cancel₀ hc,
    scaledVelocity_one]

/-- The inverse scaling recovers the stress field. -/
theorem scaledStress_inv {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (S : ℝ → Tensor) : scaledStress a⁻¹ b⁻¹ c⁻¹ (scaledStress a b c S) = S := by
  rw [scaledStress_comp]
  simp only [mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, mul_inv_cancel₀ hc,
    scaledStress_one]

/-- The inverse scaling recovers the pressure field. -/
theorem scaledPressure_inv {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (π : ℝ → Scalar) : scaledPressure a⁻¹ b⁻¹ c⁻¹ (scaledPressure a b c π) = π := by
  rw [scaledPressure_comp]
  simp only [mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, mul_inv_cancel₀ hc,
    scaledPressure_one]

/-- The scaled stress of a pointwise symmetric stress is pointwise symmetric. -/
theorem scaled_stress_symmetric {a b c : ℝ} {S : ℝ → Tensor}
    (h : ∀ t x i j, S t x i j = S t x j i) (t : ℝ) (x : X) (i j : I3) :
    scaledStress a b c S t x i j = scaledStress a b c S t x j i := by
  simp only [scaledStress, Matrix.smul_apply]
  rw [h]

/-! ## 8. Transfer of the equations -/

/-- The unit-coefficient equations transfer to the original coefficients under the scaling,
provided `α = γβ`, `α = μβ²`, `γ² = μ₁μ₂` and `α ≠ 0`. The parameter `b` is unchanged. -/
theorem scaled_equations {μ μ₁ μ₂ b α β γ : ℝ} (hαβ : α = γ * β)
    (hαμ : α = μ * β ^ 2) (hγ : γ ^ 2 = μ₁ * μ₂) (hα : α ≠ 0)
    {J : Set ℝ} {v : ℝ → Vector} {S : ℝ → Tensor} {π : ℝ → Scalar}
    (h : OldroydBEquationsOn J 1 0 1 1 b v S π) :
    OldroydBEquationsOn (timeScale α J) μ 0 μ₁ μ₂ b
      (scaledVelocity α β γ v) (scaledStress α β μ₂ S) (scaledPressure α β γ π) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht x i
    have hJ : α * t ∈ J := ht
    have hbase := h.momentum (α * t) hJ (β • x) i
    change dtOn (timeScale α J) (fun s y => γ * v (α * s) (β • y) i) t x
        + advectVector (fun y => γ • v (α * t) (β • y))
            (fun y => γ • v (α * t) (β • y)) x i
        - μ * lapVelocity (fun y => γ • v (α * t) (β • y)) x i
        + gradScalar (fun y => γ ^ 2 * π (α * t) (β • y)) x i
      = μ₁ * divTensor (fun y => μ₂ • S (α * t) (β • y)) x i
    rw [dtOn_scale J α β γ hα (fun σ y => v σ y i) t x]
    rw [advect_vector_scale β γ γ (v (α * t)) (v (α * t))]
    rw [lap_velocity_scale β γ (v (α * t))]
    rw [grad_scalar_scale β (γ ^ 2) (π (α * t))]
    rw [div_tensor_scale β μ₂ (S (α * t))]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hbase' : dtOn J (fun s y => v s y i) (α * t) (β • x)
        + advectVector (v (α * t)) (v (α * t)) (β • x) i
        - lapVelocity (v (α * t)) (β • x) i
        + gradScalar (π (α * t)) (β • x) i
        = divTensor (S (α * t)) (β • x) i := by
      simpa using hbase
    have h1 : γ * α = γ ^ 2 * β := by rw [hαβ]; ring
    have h2 : γ * α = μ * γ * β ^ 2 := by rw [hαμ]; ring
    have h3 : γ * α = μ₁ * μ₂ * β := by
      calc γ * α = γ * (γ * β) := by rw [hαβ]
        _ = γ ^ 2 * β := by ring
        _ = μ₁ * μ₂ * β := by rw [hγ]
    linear_combination (γ * α) * hbase'
      - (advectVector (v (α * t)) (v (α * t)) (β • x) i
          + gradScalar (π (α * t)) (β • x) i) * h1
      + (lapVelocity (v (α * t)) (β • x) i) * h2
      + (divTensor (S (α * t)) (β • x) i) * h3
  · intro t ht x i j
    have hJ : α * t ∈ J := ht
    have hbase := h.constitutive (α * t) hJ (β • x) i j
    change dtOn (timeScale α J) (fun s y => μ₂ * S (α * s) (β • y) i j) t x
        + advectTensor (fun y => γ • v (α * t) (β • y))
            (fun y => μ₂ • S (α * t) (β • y)) x i j
        + 0 * (μ₂ * S (α * t) (β • x) i j)
        + objectiveQ b (fun y => μ₂ • S (α * t) (β • y))
            (fun y => γ • v (α * t) (β • y)) x i j
      = μ₂ * strain (fun y => γ • v (α * t) (β • y)) x i j
    rw [dtOn_scale J α β μ₂ hα (fun σ y => S σ y i j) t x]
    rw [advect_tensor_scale β γ μ₂ (v (α * t)) (S (α * t))]
    rw [objective_q_scale b β μ₂ γ (S (α * t)) (v (α * t))]
    rw [strain_scale β γ (v (α * t))]
    simp only [Matrix.smul_apply, smul_eq_mul, zero_mul]
    have hbase' : dtOn J (fun s y => S s y i j) (α * t) (β • x)
        + advectTensor (v (α * t)) (S (α * t)) (β • x) i j
        + objectiveQ b (S (α * t)) (v (α * t)) (β • x) i j
        = strain (v (α * t)) (β • x) i j := by
      simpa using hbase
    have h1 : α = γ * β := hαβ
    linear_combination (μ₂ * γ * β) * hbase'
      + (μ₂ * dtOn J (fun s y => S s y i j) (α * t) (β • x)) * h1
  · intro t ht x
    have hJ : α * t ∈ J := ht
    have hbase := h.incompressible (α * t) hJ (β • x)
    change divVelocity (fun y => γ • v (α * t) (β • y)) x = 0
    rw [div_velocity_scale β γ (v (α * t))]
    simp only [hbase, mul_zero]

/-- General coefficient transfer. If `(u, τ, p)` solves the equations with coefficients
`(m0, m1, m2)` and the amplitudes `g`, `c` and the frequencies `a`, `β` satisfy `a = gβ`,
`n0 g β² = g a m0`, `n1 c β = g a m1` and `n2 g β = c a m2`, then the scaled fields solve
the equations with coefficients `(n0, n1, n2)`. The pressure amplitude is `g²`; the
parameter `b` is unchanged. -/
theorem scaled_equations_general {m0 m1 m2 n0 n1 n2 a β g c b : ℝ}
    (ha : a = g * β) (hn0 : n0 * g * β ^ 2 = g * a * m0)
    (hn1 : n1 * c * β = g * a * m1) (hn2 : n2 * g * β = c * a * m2)
    (ha0 : a ≠ 0) {J : Set ℝ} {u : ℝ → Vector} {τ : ℝ → Tensor} {p : ℝ → Scalar}
    (h : OldroydBEquationsOn J m0 0 m1 m2 b u τ p) :
    OldroydBEquationsOn (timeScale a J) n0 0 n1 n2 b
      (scaledVelocity a β g u) (scaledStress a β c τ) (scaledPressure a β g p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht x i
    have hJ : a * t ∈ J := ht
    have hbase := h.momentum (a * t) hJ (β • x) i
    change dtOn (timeScale a J) (fun s y => g * u (a * s) (β • y) i) t x
        + advectVector (fun y => g • u (a * t) (β • y))
            (fun y => g • u (a * t) (β • y)) x i
        - n0 * lapVelocity (fun y => g • u (a * t) (β • y)) x i
        + gradScalar (fun y => g ^ 2 * p (a * t) (β • y)) x i
      = n1 * divTensor (fun y => c • τ (a * t) (β • y)) x i
    rw [dtOn_scale J a β g ha0 (fun σ y => u σ y i) t x]
    rw [advect_vector_scale β g g (u (a * t)) (u (a * t))]
    rw [lap_velocity_scale β g (u (a * t))]
    rw [grad_scalar_scale β (g ^ 2) (p (a * t))]
    rw [div_tensor_scale β c (τ (a * t))]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hbase' : dtOn J (fun s y => u s y i) (a * t) (β • x)
        + advectVector (u (a * t)) (u (a * t)) (β • x) i
        - m0 * lapVelocity (u (a * t)) (β • x) i
        + gradScalar (p (a * t)) (β • x) i
        = m1 * divTensor (τ (a * t)) (β • x) i := by
      simpa using hbase
    linear_combination (g * a) * hbase'
      - (g * advectVector (u (a * t)) (u (a * t)) (β • x) i
          + g * gradScalar (p (a * t)) (β • x) i) * ha
      - (lapVelocity (u (a * t)) (β • x) i) * hn0
      - (divTensor (τ (a * t)) (β • x) i) * hn1
  · intro t ht x i j
    have hJ : a * t ∈ J := ht
    have hbase := h.constitutive (a * t) hJ (β • x) i j
    change dtOn (timeScale a J) (fun s y => c * τ (a * s) (β • y) i j) t x
        + advectTensor (fun y => g • u (a * t) (β • y))
            (fun y => c • τ (a * t) (β • y)) x i j
        + 0 * (c * τ (a * t) (β • x) i j)
        + objectiveQ b (fun y => c • τ (a * t) (β • y))
            (fun y => g • u (a * t) (β • y)) x i j
      = n2 * strain (fun y => g • u (a * t) (β • y)) x i j
    rw [dtOn_scale J a β c ha0 (fun σ y => τ σ y i j) t x]
    rw [advect_tensor_scale β g c (u (a * t)) (τ (a * t))]
    rw [objective_q_scale b β c g (τ (a * t)) (u (a * t))]
    rw [strain_scale β g (u (a * t))]
    simp only [Matrix.smul_apply, smul_eq_mul, zero_mul]
    have hbase' : dtOn J (fun s y => τ s y i j) (a * t) (β • x)
        + advectTensor (u (a * t)) (τ (a * t)) (β • x) i j
        + objectiveQ b (τ (a * t)) (u (a * t)) (β • x) i j
        = m2 * strain (u (a * t)) (β • x) i j := by
      simpa using hbase
    linear_combination (c * a) * hbase'
      - (c * advectTensor (u (a * t)) (τ (a * t)) (β • x) i j
          + c * objectiveQ b (τ (a * t)) (u (a * t)) (β • x) i j) * ha
      - (strain (u (a * t)) (β • x) i j) * hn2
  · intro t ht x
    have hJ : a * t ∈ J := ht
    have hbase := h.incompressible (a * t) hJ (β • x)
    change divVelocity (fun y => g • u (a * t) (β • y)) x = 0
    rw [div_velocity_scale β g (u (a * t))]
    simp only [hbase, mul_zero]

/-- The canonical scaling with `γ = √(μ₁μ₂)`, `β = γ/μ`, `α = γ²/μ` maps a unit-coefficient
solution to a solution of the original positive-coefficient system, with `b` unchanged. -/
theorem scaled_equations_of_pos {μ μ₁ μ₂ b : ℝ} (hμ : 0 < μ) (h₁ : 0 < μ₁)
    (h₂ : 0 < μ₂) {J : Set ℝ} {v : ℝ → Vector} {S : ℝ → Tensor} {π : ℝ → Scalar}
    (h : OldroydBEquationsOn J 1 0 1 1 b v S π) :
    OldroydBEquationsOn (timeScale (scaleAlpha μ (scaleGamma μ₁ μ₂)) J) μ 0 μ₁ μ₂ b
      (scaledVelocity (scaleAlpha μ (scaleGamma μ₁ μ₂)) (scaleBeta μ (scaleGamma μ₁ μ₂))
        (scaleGamma μ₁ μ₂) v)
      (scaledStress (scaleAlpha μ (scaleGamma μ₁ μ₂)) (scaleBeta μ (scaleGamma μ₁ μ₂))
        μ₂ S)
      (scaledPressure (scaleAlpha μ (scaleGamma μ₁ μ₂)) (scaleBeta μ (scaleGamma μ₁ μ₂))
        (scaleGamma μ₁ μ₂) π) :=
  scaled_equations (scale_alpha_eq_gamma_mul_beta (ne_of_gt hμ))
    (scale_alpha_eq_mu_mul_beta_sq (ne_of_gt hμ))
    (scale_gamma_sq (le_of_lt h₁) (le_of_lt h₂))
    (ne_of_gt (scale_alpha_pos_of_pos hμ h₁ h₂)) h

/-- The reciprocal amplitudes satisfy the coefficient identities that make the general
transfer applicable in the reverse direction. -/
theorem inverse_amplitude_identities {μ μ₁ μ₂ : ℝ} (hμ : 0 < μ) (h₁ : 0 < μ₁)
    (h₂ : 0 < μ₂) :
    let γ := scaleGamma μ₁ μ₂
    let β := scaleBeta μ γ
    let α := scaleAlpha μ γ
    α⁻¹ = γ⁻¹ * β⁻¹ ∧ γ⁻¹ * (β⁻¹) ^ 2 = γ⁻¹ * α⁻¹ * μ ∧
      μ₂⁻¹ * β⁻¹ = γ⁻¹ * α⁻¹ * μ₁ ∧ γ⁻¹ * β⁻¹ = μ₂⁻¹ * α⁻¹ * μ₂ := by
  dsimp only
  have hμ0 : μ ≠ 0 := ne_of_gt hμ
  have h₁0 : μ₁ ≠ 0 := ne_of_gt h₁
  have h₂0 : μ₂ ≠ 0 := ne_of_gt h₂
  have hβ0 : scaleBeta μ (scaleGamma μ₁ μ₂) ≠ 0 :=
    ne_of_gt (scale_beta_pos_of_pos hμ h₁ h₂)
  have hαβ := scale_alpha_eq_gamma_mul_beta (γ := scaleGamma μ₁ μ₂) hμ0
  have hαμ := scale_alpha_eq_mu_mul_beta_sq (γ := scaleGamma μ₁ μ₂) hμ0
  have hγsq := scale_gamma_sq (le_of_lt h₁) (le_of_lt h₂)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hαβ, mul_inv]
  · rw [hαμ, mul_inv, inv_pow]
    field_simp
  · rw [hαβ, mul_inv]
    field_simp [hγsq]
    rw [hγsq]
    field_simp
  · rw [hαβ, mul_inv]
    field_simp

/-- The canonical scaling is invertible: with the reciprocal amplitudes it maps a solution of
the original positive-coefficient system to a solution of the unit-coefficient system, with
`b` unchanged. -/
theorem unscaled_equations {μ μ₁ μ₂ b : ℝ} (hμ : 0 < μ) (h₁ : 0 < μ₁) (h₂ : 0 < μ₂)
    {J : Set ℝ} {u : ℝ → Vector} {τ : ℝ → Tensor} {p : ℝ → Scalar}
    (h : OldroydBEquationsOn J μ 0 μ₁ μ₂ b u τ p) :
    OldroydBEquationsOn
      (timeScale (scaleAlpha μ (scaleGamma μ₁ μ₂))⁻¹ J) 1 0 1 1 b
      (scaledVelocity (scaleAlpha μ (scaleGamma μ₁ μ₂))⁻¹
        (scaleBeta μ (scaleGamma μ₁ μ₂))⁻¹ (scaleGamma μ₁ μ₂)⁻¹ u)
      (scaledStress (scaleAlpha μ (scaleGamma μ₁ μ₂))⁻¹
        (scaleBeta μ (scaleGamma μ₁ μ₂))⁻¹ (μ₂)⁻¹ τ)
      (scaledPressure (scaleAlpha μ (scaleGamma μ₁ μ₂))⁻¹
        (scaleBeta μ (scaleGamma μ₁ μ₂))⁻¹ (scaleGamma μ₁ μ₂)⁻¹ p) := by
  obtain ⟨ha, hn0, hn1, hn2⟩ := inverse_amplitude_identities hμ h₁ h₂
  exact scaled_equations_general ha (by simpa using hn0) (by simpa using hn1)
    (by simpa using hn2) (ne_of_gt (scale_alpha_inv_pos_of_pos hμ h₁ h₂)) h

end OldroydB
