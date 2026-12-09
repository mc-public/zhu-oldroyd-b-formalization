module

public import OldroydB.LerayL2
public import OldroydB.SpectralDerivative
public import OldroydB.SchwartzTestDensity

/-!
# The Leray projection fixes a divergence-free `L²` field

For a real vector field with `C¹` components in `L²` and vanishing pointwise divergence, the
distributional divergence `∑ⱼ ∂ⱼ vⱼ` vanishes. Testing it on compactly supported Schwartz
functions uses only the classical partial derivatives, so no `L²` hypothesis on `∂ⱼv` is
needed. After the Fourier transform the sum of the weak derivatives becomes the temperate
product `∑ⱼ ξⱼ v̂ⱼ`, whose vanishing almost everywhere makes the Leray symbol act as the
identity. No projection, no boundary condition and no `L²` hypothesis on first derivatives is
used.
-/

public section

namespace OldroydB

open MeasureTheory
open scoped BigOperators ContDiff LineDeriv SchwartzMap FourierTransform

/-! ## Locally integrable temperate products -/

/-- A continuous factor times an `L²` field is locally integrable. -/
private theorem locallyIntegrable_mul_complexL2 (f : ComplexL2) {a : X → ℂ} (ha : Continuous a) :
    LocallyIntegrable (fun x ↦ a x * f x) (volume : Measure X) := by
  have hf : LocallyIntegrable (f : X → ℂ) volume := (Lp.memLp f).locallyIntegrable (by norm_num)
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨C, hC⟩ := hK.bddAbove_image (ha.norm.continuousOn)
  have hfK : Integrable (f : X → ℂ) (volume.restrict K) := hf.integrableOn_isCompact hK
  refine (hfK.norm.const_mul C).mono'
    (ha.aestronglyMeasurable.mul hfK.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  exact (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right (hC ⟨x, hx, rfl⟩) (norm_nonneg _))

/-- Testing a temperate left multiplication on a Schwartz function. -/
private theorem smulLeftCLM_apply_integral (f : ComplexL2) {a : X → ℂ}
    (ha : a.HasTemperateGrowth) (ψ : 𝓢(X, ℂ)) :
    TemperedDistribution.smulLeftCLM ℂ a (f : 𝓢'(X, ℂ)) ψ = ∫ x, ψ x * (a x * f x) := by
  rw [TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x ↦ by
    change (SchwartzMap.smulLeftCLM ℂ a ψ) x • f x = ψ x * (a x * f x)
    rw [SchwartzMap.smulLeftCLM_apply_apply ha]
    simp only [smul_eq_mul]
    ring

/-- A Schwartz test times a temperate factor times an `L²` field is integrable. -/
private theorem integrable_schwartz_temperate_mul (f : ComplexL2) {a : X → ℂ}
    (ha : a.HasTemperateGrowth) (ψ : 𝓢(X, ℂ)) :
    Integrable (fun x ↦ ψ x * (a x * f x)) (volume : Measure X) := by
  have hmem : MemLp (fun x ↦ (SchwartzMap.smulLeftCLM ℂ a ψ : 𝓢(X, ℂ)) x) 2
      (volume : Measure X) :=
    (SchwartzMap.smulLeftCLM ℂ a ψ).memLp 2 (volume : Measure X)
  have hf : MemLp (fun x ↦ (f : X → ℂ) x) 2 (volume : Measure X) := Lp.memLp f
  have h := hmem.integrable_mul hf
  refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [SchwartzMap.smulLeftCLM_apply_apply ha, Pi.mul_apply, smul_eq_mul]
  ring

/-- A finite sum of temperate products vanishing as a tempered distribution vanishes almost
everywhere. -/
theorem ae_finset_sum_mul_eq_zero (f : I3 → ComplexL2) {a : I3 → X → ℂ}
    (ha : ∀ j, (a j).HasTemperateGrowth)
    (h : (∑ j : I3, TemperedDistribution.smulLeftCLM ℂ (a j) (f j : 𝓢'(X, ℂ))) = 0) :
    ∀ᵐ ξ ∂(volume : Measure X), ∑ j : I3, a j ξ * f j ξ = 0 := by
  have hloc : LocallyIntegrable (fun ξ ↦ ∑ j : I3, a j ξ * f j ξ) (volume : Measure X) := by
    have h' : ∀ j : I3, LocallyIntegrable (fun ξ ↦ a j ξ * f j ξ) (volume : Measure X) :=
      fun j ↦ locallyIntegrable_mul_complexL2 (f j) (ha j).1.continuous
    simpa using locallyIntegrable_finsetSum Finset.univ (fun j _ ↦ h' j)
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
  intro χ hχ hχK
  have hψK : HasCompactSupport (Complex.ofRealCLM ∘ χ) := hχK.comp_left rfl
  have hψD : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ χ) := Complex.ofRealCLM.contDiff.comp hχ
  let ψ : 𝓢(X, ℂ) := hψK.toSchwartzMap hψD
  have hψ (x : X) : ψ x = (χ x : ℂ) := rfl
  have hp : (∑ j : I3, TemperedDistribution.smulLeftCLM ℂ (a j) (f j : 𝓢'(X, ℂ))) ψ = 0 := by
    rw [h]
    rfl
  have hsplit : (∑ j : I3, TemperedDistribution.smulLeftCLM ℂ (a j) (f j : 𝓢'(X, ℂ))) ψ
      = ∑ j : I3, (TemperedDistribution.smulLeftCLM ℂ (a j) (f j : 𝓢'(X, ℂ))) ψ := by simp
  rw [hsplit, Finset.sum_congr rfl
    (fun j _ ↦ smulLeftCLM_apply_integral (f j) (ha j) ψ)] at hp
  have hcalc : (∫ x, ψ x * (∑ j : I3, a j x * f j x))
      = ∑ j : I3, ∫ x, ψ x * (a j x * f j x) := by
    simp only [Finset.mul_sum]
    rw [integral_finsetSum Finset.univ
      (fun j _ ↦ integrable_schwartz_temperate_mul (f j) (ha j) ψ)]
  rw [← hcalc] at hp
  simpa only [hψ, Complex.real_smul] using hp

/-! ## The distributional divergence vanishes -/

/-- The finite sum of the distributional partials of a divergence-free field is zero. Only the
classical partial derivatives are paired with a compactly supported test. -/
theorem sum_partial_scalarDistribution_eq_zero (v : Vector)
    (hv : ∀ j : I3, ContDiff ℝ 1 (fun x ↦ v x j)) (hvel : VelocityL2 v)
    (hdiv : ∀ x, divVelocity v x = 0) :
    (∑ j : I3, ∂_{e j} (scalarDistribution (fun x ↦ v x j) (hvel j))) = 0 := by
  apply tempered_eq_of_compact_tests
  intro ψ hψ
  have hcont (j : I3) : Continuous (fun x ↦ ((dx j (fun y ↦ v y j) x : ℝ) : ℂ)) :=
    Complex.ofRealCLM.continuous.comp
      (((hv j).continuous_fderiv_apply (by norm_num)).comp
        (continuous_id.prodMk (continuous_const : Continuous fun _ : X ↦ e j)))
  have hint (j : I3) : Integrable (fun x ↦ ψ x * ((dx j (fun y ↦ v y j) x : ℝ) : ℂ))
      (volume : Measure X) :=
    (hcont j).locallyIntegrable.integrable_smul_left_of_hasCompactSupport ψ.continuous hψ
  have hterm (j : I3) : (∂_{e j} (scalarDistribution (fun x ↦ v x j) (hvel j))) ψ
      = ∫ x, ψ x * ((dx j (fun y ↦ v y j) x : ℝ) : ℂ) :=
    scalarDistribution_partial_apply j (hvel j) ((hv j).differentiable (by norm_num)) ψ (hint j)
  have hsplit : (∑ j : I3, ∂_{e j} (scalarDistribution (fun x ↦ v x j) (hvel j))) ψ
      = ∑ j : I3, (∂_{e j} (scalarDistribution (fun x ↦ v x j) (hvel j))) ψ := by simp
  rw [hsplit, Finset.sum_congr rfl (fun j _ ↦ hterm j)]
  have hcombine : (∑ j : I3, ∫ x, ψ x * ((dx j (fun y ↦ v y j) x : ℝ) : ℂ))
      = ∫ x, ψ x * ((divVelocity v x : ℝ) : ℂ) := by
    rw [← integral_finsetSum Finset.univ (fun j _ ↦ hint j)]
    apply integral_congr_ae
    filter_upwards with x
    have hd : divVelocity v x = ∑ j : I3, dx j (fun y ↦ v y j) x := by
      simp only [divVelocity, gradVelocity, Matrix.of_apply]
    have hcast : ((∑ j : I3, dx j (fun y ↦ v y j) x : ℝ) : ℂ)
        = ∑ j : I3, ((dx j (fun y ↦ v y j) x : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hd, hcast, Finset.mul_sum]
  rw [hcombine]
  have hzero : (∫ x, ψ x * ((divVelocity v x : ℝ) : ℂ)) = 0 := by
    simp only [hdiv, Complex.ofReal_zero, mul_zero, integral_zero]
  rw [hzero]
  simp

/-! ## The transverse sum of the spectrum vanishes -/

/-- Fourier transform of one distributional partial, in terms of the `L²` coordinate spectrum. -/
private theorem fourier_partial_scalarDistribution (j : I3) (f : Scalar) (hf : ScalarL2 f) :
    𝓕 (∂_{e j} (scalarDistribution f hf))
      = (2 * (Real.pi : ℂ) * Complex.I) •
          TemperedDistribution.smulLeftCLM ℂ (fun ξ : X ↦ (inner ℝ ξ (e j) : ℂ))
            (fourierCoordL2 f hf : 𝓢'(X, ℂ)) := by
  simp only [scalarDistribution, TemperedDistribution.fourier_lineDerivOp_eq,
    Lp.fourier_toTemperedDistribution_eq]
  rfl

/-- The transverse sum `∑ⱼ ξⱼ v̂ⱼ` vanishes almost everywhere for a divergence-free field. -/
theorem sum_spectrum_eq_zero (v : Vector) (hv : ∀ j : I3, ContDiff ℝ 1 (fun x ↦ v x j))
    (hvel : VelocityL2 v) (hdiv : ∀ x, divVelocity v x = 0) :
    ∀ᵐ ξ ∂(volume : Measure X), ∑ j : I3, (ξ j : ℂ) * vectorSpectrum v ξ j = 0 := by
  have hdist := sum_partial_scalarDistribution_eq_zero v hv hvel hdiv
  have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := mul_ne_zero
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hzero : (∑ j : I3, TemperedDistribution.smulLeftCLM ℂ
      (fun ξ : X ↦ (inner ℝ ξ (e j) : ℂ))
        (fourierCoordL2 (fun x ↦ v x j) (hvel j) : 𝓢'(X, ℂ))) = 0 := by
    ext1 ψ
    have hterm (j : I3) :
        (TemperedDistribution.smulLeftCLM ℂ (fun ξ : X ↦ (inner ℝ ξ (e j) : ℂ))
          (fourierCoordL2 (fun x ↦ v x j) (hvel j) : 𝓢'(X, ℂ))) ψ
          = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
              (∂_{e j} (scalarDistribution (fun x ↦ v x j) (hvel j))) (𝓕 ψ) := by
      have h := congrArg (fun T : 𝓢'(X, ℂ) ↦ T ψ)
        (fourier_partial_scalarDistribution j (fun x ↦ v x j) (hvel j))
      simp only [smul_apply, smul_eq_mul, TemperedDistribution.fourier_apply] at h
      rw [h, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    have hsplit : (∑ j : I3, TemperedDistribution.smulLeftCLM ℂ
        (fun ξ : X ↦ (inner ℝ ξ (e j) : ℂ))
          (fourierCoordL2 (fun x ↦ v x j) (hvel j) : 𝓢'(X, ℂ))) ψ
        = ∑ j : I3, (TemperedDistribution.smulLeftCLM ℂ
          (fun ξ : X ↦ (inner ℝ ξ (e j) : ℂ))
            (fourierCoordL2 (fun x ↦ v x j) (hvel j) : 𝓢'(X, ℂ))) ψ := by simp
    have hsum2 : (∑ j : I3,
        (∂_{e j} (scalarDistribution (fun x ↦ v x j) (hvel j))) (𝓕 ψ))
        = (∑ j : I3, ∂_{e j} (scalarDistribution (fun x ↦ v x j) (hvel j))) (𝓕 ψ) := by
      simp
    rw [hsplit, Finset.sum_congr rfl (fun j _ ↦ hterm j), ← Finset.mul_sum, hsum2, hdist]
    simp
  have hae := ae_finset_sum_mul_eq_zero (fun j ↦ fourierCoordL2 (fun x ↦ v x j) (hvel j))
    (a := fun j ξ ↦ (inner ℝ ξ (e j) : ℂ)) (fun j ↦ by fun_prop) hzero
  have he (k : I3) (ξ : X) : inner ℝ ξ (e k) = ξ k := by
    simp [e, EuclideanSpace.inner_single_right]
  filter_upwards [hae] with ξ hξ
  calc ∑ j : I3, (ξ j : ℂ) * vectorSpectrum v ξ j
      = ∑ j : I3, (inner ℝ ξ (e j) : ℂ) * fourierCoordL2 (fun x ↦ v x j) (hvel j) ξ := by
        refine Finset.sum_congr rfl (fun j _ ↦ ?_)
        simp only [he j, vectorSpectrum, fourierCoord_eq_coe (hvel j)]
    _ = 0 := hξ

/-! ## The projection acts as the identity -/

/-- A divergence-free `L²` field with `C¹` components is fixed by the Leray projection. -/
theorem projectedSpectrum_eq_vectorSpectrum_of_divVelocity (v : Vector)
    (hv : ∀ j : I3, ContDiff ℝ 1 (fun x ↦ v x j)) (hvel : VelocityL2 v)
    (hdiv : ∀ x, divVelocity v x = 0) :
    ∀ᵐ ξ ∂(volume : Measure X), projectedSpectrum v ξ = vectorSpectrum v ξ := by
  filter_upwards [sum_spectrum_eq_zero v hv hvel hdiv] with ξ hξ
  funext i
  simp only [projectedSpectrum, leraySymbol]
  rw [hξ, mul_zero, sub_zero]

end OldroydB
