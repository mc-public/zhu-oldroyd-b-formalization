module

public import OldroydB.SpectralDerivative

/-! # Frequency truncation on complex `L²` spectra

The indicator of the closed frequency ball `B_R` defines an orthogonal frequency
truncation `freqTrunc` of `ComplexL2`, and Friedrichs' spatial truncation
`spatialTrunc R f = ℱ⁻ (1_{B_R} • ℱ f)`. We record the almost-everywhere spectral
formula, the `L²` contraction and idempotence of both operations. These are the first
ingredients of an X03 Friedrichs argument; nothing here asserts a PDE, a local existence
statement, or preservation of any particular value. -/

@[expose] public noncomputable section

namespace OldroydB

open MeasureTheory
open scoped FourierTransform

/-- The closed frequency ball of radius `R` in the Fourier domain. -/
def freqBall (R : ℝ) : Set X := Metric.closedBall (0 : X) R

lemma measurableSet_freqBall (R : ℝ) : MeasurableSet (freqBall R) :=
  Metric.isClosed_closedBall.measurableSet

/-- The indicator of the frequency ball, viewed as a Fourier multiplier. -/
def freqBallIndicator (R : ℝ) : X → ℂ := (freqBall R).indicator 1

/-- Frequency truncation of an `L²` spectrum: multiply by the indicator of `freqBall R`. -/
def freqTrunc (R : ℝ) (g : ComplexL2) : ComplexL2 :=
  ((Lp.memLp g).indicator (measurableSet_freqBall R).nullMeasurableSet).toLp
    ((freqBall R).indicator ⇑g)

/-- Friedrichs' spatial truncation `ℱ⁻ (1_{B_R} • ℱ f)`, defined directly by Plancherel. -/
def spatialTrunc (R : ℝ) (f : ComplexL2) : ComplexL2 :=
  𝓕⁻ (freqTrunc R (𝓕 f))

/-- The frequency truncation is the pointwise indicator of the ball, almost everywhere. -/
theorem freqTrunc_apply_ae (R : ℝ) (g : ComplexL2) :
    (freqTrunc R g : X → ℂ) =ᵐ[volume] (freqBall R).indicator ⇑g :=
  MemLp.coeFn_toLp _

/-- The same truncation as a multiplication by the real frequency multiplier. -/
theorem freqTrunc_apply_ae_mul (R : ℝ) (g : ComplexL2) :
    (freqTrunc R g : X → ℂ) =ᵐ[volume] freqBallIndicator R * ⇑g := by
  filter_upwards [freqTrunc_apply_ae R g] with x hx
  rw [hx]
  by_cases hmem : x ∈ freqBall R
  · simp [freqBallIndicator, Set.indicator, hmem]
  · simp [freqBallIndicator, Set.indicator, hmem]

/-- Frequency truncation is an `L²` contraction. -/
theorem norm_freqTrunc_le (R : ℝ) (g : ComplexL2) : ‖freqTrunc R g‖ ≤ ‖g‖ := by
  rw [freqTrunc, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp g).eLpNorm_ne_top
    (eLpNorm_indicator_le (⇑g) (measurableSet_freqBall R).nullMeasurableSet)

/-- The Fourier transform of the spatial truncation is the frequency truncation. -/
theorem fourier_spatialTrunc (R : ℝ) (f : ComplexL2) :
    𝓕 (spatialTrunc R f) = freqTrunc R (𝓕 f) :=
  FourierInvPair.fourier_fourierInv_eq (freqTrunc R (𝓕 f))

/-- Almost-everywhere form of the spectral formula for the spatial truncation. -/
theorem fourier_spatialTrunc_ae (R : ℝ) (f : ComplexL2) :
    ((𝓕 (spatialTrunc R f) : ComplexL2) : X → ℂ) =ᵐ[volume]
      (freqBall R).indicator ⇑((𝓕 f : ComplexL2)) := by
  rw [fourier_spatialTrunc]
  exact freqTrunc_apply_ae R (𝓕 f)

/-- The spatial truncation is an `L²` contraction (Plancherel plus the frequency bound). -/
theorem norm_spatialTrunc_le (R : ℝ) (f : ComplexL2) : ‖spatialTrunc R f‖ ≤ ‖f‖ := by
  rw [spatialTrunc]
  calc ‖𝓕⁻ (freqTrunc R (𝓕 f))‖ = ‖freqTrunc R (𝓕 f)‖ := by
        rw [← Lp.norm_fourier_eq (𝓕⁻ (freqTrunc R (𝓕 f))),
          FourierInvPair.fourier_fourierInv_eq]
    _ ≤ ‖𝓕 f‖ := norm_freqTrunc_le R (𝓕 f)
    _ = ‖f‖ := Lp.norm_fourier_eq f

/-- Frequency truncation is idempotent. -/
theorem freqTrunc_idem (R : ℝ) (g : ComplexL2) :
    freqTrunc R (freqTrunc R g) = freqTrunc R g := by
  apply Lp.ext
  filter_upwards [freqTrunc_apply_ae R (freqTrunc R g), freqTrunc_apply_ae R g] with x h1 h2
  rw [h1]
  by_cases hx : x ∈ freqBall R
  · simp [Set.indicator, hx]
  · rw [h2]
    simp [Set.indicator, hx]

/-- Spatial truncation is idempotent: it is an orthogonal projection. -/
theorem spatialTrunc_idem (R : ℝ) (f : ComplexL2) :
    spatialTrunc R (spatialTrunc R f) = spatialTrunc R f := by
  calc spatialTrunc R (spatialTrunc R f)
      = 𝓕⁻ (freqTrunc R (𝓕 (spatialTrunc R f))) := rfl
    _ = 𝓕⁻ (freqTrunc R (freqTrunc R (𝓕 f))) := by rw [fourier_spatialTrunc]
    _ = 𝓕⁻ (freqTrunc R (𝓕 f)) := by rw [freqTrunc_idem]
    _ = spatialTrunc R f := rfl

end OldroydB
