module

public import OldroydB.Fields
public import Mathlib.Analysis.Fourier.LpSpace

/-!
# The small-data norm and the three energies of Zhu (JFA 2018)

We use mathlib's Plancherel transform, with kernel `exp(-2πi x·ξ)`. All squared norms are
nonnegative extended integrals. The integer-order `Hᵏ` convention is the sum of the squared
`L²` norms of *all ordered derivatives* of orders `0,…,k`, as in (3.4). Thus, with
`r = 2π‖ξ‖`, the squared weight for `‖|D|ᵈ f‖_{Hᵏ}` is `r^(2d) ∑_{j=0}^k r^(2j)`.
In particular `d = -1` really tests low-frequency integrability, not merely `H²` regularity.
-/

@[expose] public noncomputable section

namespace OldroydB

open MeasureTheory
open scoped BigOperators Classical ENNReal

/-- Domain of the complex `L²` Fourier transform applied to a real scalar field. -/
def ScalarL2 (f : Scalar) : Prop := MemLp (fun x ↦ (f x : ℂ)) 2 (volume : Measure X)

/-- Each Cartesian component of the velocity belongs to `L²`. -/
def VelocityL2 (u : Vector) : Prop := ∀ i : I3, ScalarL2 (fun x ↦ u x i)

/-- Each matrix entry of the stress belongs to `L²`. -/
def StressL2 (τ : Tensor) : Prop := ∀ i j : I3, ScalarL2 (fun x ↦ τ x i j)

/-- Fourier transform in `L²`, obtained by extending the transform from Schwartz functions. -/
def fourierCoordL2 (f : Scalar) (hf : ScalarL2 f) : Lp (α := X) ℂ 2 :=
  Lp.fourierTransformₗᵢ X ℂ (MemLp.toLp (fun x ↦ (f x : ℂ)) hf)

/-- A representative of the Fourier transform when `ScalarL2 f`; identities between these
representatives are understood a.e. Outside that domain the value is a placeholder: every
field norm below checks the domain separately and returns `∞` on failure. -/
def fourierCoord (f : Scalar) (ξ : X) : ℂ := if hf : ScalarL2 f then fourierCoordL2 f hf ξ else 0

/-- Componentwise velocity spectrum, interpreted under `VelocityL2 u`. -/
def vectorSpectrum (u : Vector) (ξ : X) : I3 → ℂ := fun i ↦ fourierCoord (fun x ↦ u x i) ξ

/-- Componentwise stress spectrum, interpreted under `StressL2 τ`. -/
def tensorSpectrum (τ : Tensor) (ξ : X) : Matrix I3 I3 ℂ :=
  fun i j ↦ fourierCoord (fun x ↦ τ x i j) ξ

/-- The real symbol of `|D| = (-Δ)^(1/2)` for mathlib's Fourier convention. -/
def absDSymbol (ξ : X) : ℝ := 2 * Real.pi * ‖ξ‖

/-- Symbol of row divergence: `(div τ)ᵢ = ∑ⱼ ∂ⱼτᵢⱼ`. -/
def divSymbol (ξ : X) (a : Matrix I3 I3 ℂ) : I3 → ℂ :=
  fun i ↦ (2 * (Real.pi : ℂ) * Complex.I) * ∑ j : I3, (ξ j : ℂ) * a i j

/-- The Leray multiplier `I - ξ ⊗ ξ / ‖ξ‖²`; at the null frequency we take the identity. -/
def leraySymbol (ξ : X) (v : I3 → ℂ) : I3 → ℂ :=
  fun i ↦ v i - ((ξ i / ‖ξ‖ ^ 2 : ℝ) : ℂ) * ∑ j : I3, (ξ j : ℂ) * v j

/-- The spectrum of `P div τ`, formed before taking any component norms. -/
def pDivSpectrum (τ : Tensor) (ξ : X) : I3 → ℂ := leraySymbol ξ (divSymbol ξ (tensorSpectrum τ ξ))

/-- Squared `Hᵏ` weight with an additional homogeneous order `d`. Real integer powers set an
inverse power to zero at `ξ = 0`, a single volume-null point, not on a neighborhood of zero. -/
def sobolevWeight (k : ℕ) (d : ℤ) (ξ : X) : ℝ≥0∞ :=
  let r := absDSymbol ξ
  ENNReal.ofReal ((r ^ d) ^ 2 * ∑ j ∈ Finset.range (k + 1), r ^ (2 * j))

/-- Integral of the weighted squared Euclidean/Frobenius component density. It is only used
below on measurable spectra: `L²` representatives and their finite Borel multiplier combinations. -/
def spectrumIntegral {ι : Type*} [Fintype ι] (k : ℕ) (d : ℤ) (F : X → ι → ℂ) : ℝ≥0∞ :=
  ∫⁻ ξ : X, sobolevWeight k d ξ * ∑ i : ι, ENNReal.ofReal (‖F ξ i‖ ^ 2)

/-- `‖|D|ᵈ u‖²_{Hᵏ}`, extended by `∞` outside the componentwise `L²` domain. -/
def vectorSobolevSq (k : ℕ) (d : ℤ) (u : Vector) : ℝ≥0∞ :=
  if VelocityL2 u then spectrumIntegral k d (vectorSpectrum u) else ∞

/-- `‖|D|ᵈ τ‖²_{Hᵏ}`, summed over all nine entries (not the matrix operator norm). -/
def tensorSobolevSq (k : ℕ) (d : ℤ) (τ : Tensor) : ℝ≥0∞ :=
  if StressL2 τ then
    spectrumIntegral (ι := I3 × I3) k d (fun ξ ij ↦ tensorSpectrum τ ξ ij.1 ij.2)
  else ∞

/-- `‖|D|ᵈ P div τ‖²_{Hᵏ}`. Only `τ` must be `L²` to form its spectrum; the integral tests
exactly the projected quantity, without imposing extra `L²` derivatives on all entries of `τ`. -/
def pDivSobolevSq (k : ℕ) (d : ℤ) (τ : Tensor) : ℝ≥0∞ :=
  if StressL2 τ then spectrumIntegral k d (pDivSpectrum τ) else ∞

/-- `‖|D|⁻¹ u‖_{H³}` from Theorem 1.1, including its homogeneous negative-order condition. -/
def hMinusOne3Vector (u : Vector) : ℝ≥0∞ := vectorSobolevSq 3 (-1) u ^ (1 / 2 : ℝ)

/-- `‖|D|⁻¹ τ‖_{H³}` from Theorem 1.1. -/
def hMinusOne3Tensor (τ : Tensor) : ℝ≥0∞ := tensorSobolevSq 3 (-1) τ ^ (1 / 2 : ℝ)

/-- The smallness quantity of Theorem 1.1: the sum of two norms, not of their squares. -/
def dataSize (u₀ : Vector) (τ₀ : Tensor) : ℝ≥0∞ := hMinusOne3Vector u₀ + hMinusOne3Tensor τ₀

/-- The time weight `1 + s` on the physical half-line. -/
def timeWeight (s : ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 + s)

/-- The basic squared norms inside the supremum in (3.1). -/
def energy0Level (u : ℝ → Vector) (τ : ℝ → Tensor) (s : ℝ) : ℝ≥0∞ :=
  vectorSobolevSq 3 (-1) (u s) + tensorSobolevSq 3 (-1) (τ s)

/-- The time integrand in (3.1). -/
def energy0Dissipation (u : ℝ → Vector) (τ : ℝ → Tensor) (s : ℝ) : ℝ≥0∞ :=
  vectorSobolevSq 3 0 (u s) + pDivSobolevSq 2 (-1) (τ s)

/-- The once-weighted quantity inside the first supremum in (3.2). -/
def energy1Level (u : ℝ → Vector) (τ : ℝ → Tensor) (s : ℝ) : ℝ≥0∞ :=
  timeWeight s * (vectorSobolevSq 2 0 (u s) + 2 * pDivSobolevSq 2 (-1) (τ s))

/-- The once-weighted time integrand in (3.2). -/
def energy1Dissipation (u : ℝ → Vector) (τ : ℝ → Tensor) (s : ℝ) : ℝ≥0∞ :=
  timeWeight s * (vectorSobolevSq 2 1 (u s) + pDivSobolevSq 1 0 (τ s))

/-- The twice-weighted quantity inside the second supremum in (3.2). -/
def energy2Level (u : ℝ → Vector) (τ : ℝ → Tensor) (s : ℝ) : ℝ≥0∞ :=
  timeWeight s ^ 2 * (vectorSobolevSq 1 1 (u s) + 2 * pDivSobolevSq 1 0 (τ s))

/-- The twice-weighted time integrand in (3.2), including the full Hessian of `u`. -/
def energy2Dissipation (u : ℝ → Vector) (τ : ℝ → Tensor) (s : ℝ) : ℝ≥0∞ :=
  timeWeight s ^ 2 * (vectorSobolevSq 1 2 (u s) + pDivSobolevSq 0 1 (τ s))

/-- Lebesgue measure on the observation interval `[0,t]`. -/
def timeMeasure (t : ℝ) : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc 0 t)

/-- The three local measurability conditions needed for the ordinary nonnegative time integrals. -/
def EnergyTimeMeasurable (u : ℝ → Vector) (τ : ℝ → Tensor) (t : ℝ) : Prop :=
  AEMeasurable (energy0Dissipation u τ) (timeMeasure t) ∧
  AEMeasurable (energy1Dissipation u τ) (timeMeasure t) ∧
  AEMeasurable (energy2Dissipation u τ) (timeMeasure t)

/-- A genuine time integral on `[0,t]`; a nonmeasurable dissipation cannot look small. -/
def dissipationIntegral (f : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  if AEMeasurable f (timeMeasure t) then ∫⁻ s, f s ∂(timeMeasure t) else ∞

/-- Pointwise supremum on the closed interval (not essential supremum), plus dissipation. -/
def supIntegralEnergy (level diss : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  (⨆ s : Set.Icc (0 : ℝ) t, level s) + dissipationIntegral diss t

/-- Zhu (3.1): the basic energy `E₀(t)`. -/
def energy0 (u : ℝ → Vector) (τ : ℝ → Tensor) (t : ℝ) : ℝ≥0∞ :=
  supIntegralEnergy (energy0Level u τ) (energy0Dissipation u τ) t

/-- Zhu (3.2), first formula: `E₁(t)`. -/
def energy1 (u : ℝ → Vector) (τ : ℝ → Tensor) (t : ℝ) : ℝ≥0∞ :=
  supIntegralEnergy (energy1Level u τ) (energy1Dissipation u τ) t

/-- Zhu (3.2), second formula: `E₂(t)`. -/
def energy2 (u : ℝ → Vector) (τ : ℝ → Tensor) (t : ℝ) : ℝ≥0∞ :=
  supIntegralEnergy (energy2Level u τ) (energy2Dissipation u τ) t

end OldroydB
