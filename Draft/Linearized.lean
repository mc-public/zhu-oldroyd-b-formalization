module

public import OldroydB.Commutator

/-! # The coupling mechanism before the nonlinear estimates (§1, equation (1.5)) -/

@[expose] public noncomputable section

namespace OldroydB.Draft

open Set

/-- Positive-time derivative of a vector field, component by component. -/
def timeDerivV (W : ℝ → Vector) : ℝ → Vector :=
  fun t x i ↦ dtOn (Ioi 0) (fun s y ↦ W s y i) t x

/-- The normalized damped wave equation (1.5), with its derivatives applied to smooth fields. -/
def DampedWave (W : ℝ → Vector) : Prop := ∀ t : ℝ, 0 < t → ∀ x i,
  timeDerivV (timeDerivV W) t x i - lapVelocity (timeDerivV W t) x i -
    (1 / 2 : ℝ) * lapVelocity (W t) x i = 0

/-- The identity `P div D(v) = (1/2) Δv` behind (1.5), on its explicit `L²` domain. -/
theorem projected_div_strain (v : Vector) (hv : ∀ i, ContDiff ℝ 3 (fun x ↦ v x i))
    (hdiv : ∀ x, divVelocity v x = 0) (hsrc : VelocityL2 (divTensor (strain v)))
    (hdst : VelocityL2 (fun x i ↦ (1 / 2 : ℝ) * lapVelocity v x i)) :
    IsLerayProjection (divTensor (strain v)) (fun x i ↦ (1 / 2 : ℝ) * lapVelocity v x i) := by
  sorry

/-- After projection, `w = P div τ` and the linearized system closes on `(u,w)`.
This target starts at that reduced system; it is *not* the nonlinear evolution equation. -/
theorem damped_wave_1_5 (u w : ℝ → Vector)
    (hu : ∀ i, ContDiffOn ℝ 4 (fun z : ℝ × X ↦ u z.1 z.2 i) {z : ℝ × X | 0 < z.1})
    (hw : ∀ i, ContDiffOn ℝ 4 (fun z : ℝ × X ↦ w z.1 z.2 i) {z : ℝ × X | 0 < z.1})
    (hmom : ∀ t : ℝ, 0 < t → ∀ x i, timeDerivV u t x i - lapVelocity (u t) x i = w t x i)
    (hstr : ∀ t : ℝ, 0 < t → ∀ x i,
      timeDerivV w t x i = (1 / 2 : ℝ) * lapVelocity (u t) x i) :
    DampedWave u ∧ DampedWave w := by
  sorry

end OldroydB.Draft
