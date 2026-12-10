module

public import OldroydB.Energy
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Fourier `H²` control on three-dimensional space

Hölder applied to `(1 + ‖ξ‖²)⁻¹` and `(1 + ‖ξ‖²) ĝ` gives a finite, fixed embedding
constant. We compare the squared Bessel multiplier to the exact ordered-derivative weight
`sobolevWeight 2 0`, including the `2π` normalization in Zhu's energies. Testing against compactly
supported smooth functions identifies the inverse Plancherel transform with the inverse integral
when the spectrum is in `L¹`. Thus the essential-supremum bound applies to general `L²` fields;
for a continuous representative it gives a bound at every spatial point.
-/

@[expose] public noncomputable section

namespace OldroydB

open MeasureTheory FourierTransform
open scoped ENNReal SchwartzMap

local notation "L²ₓ" => Lp (α := X) ℂ 2 (volume : Measure X)

/-- The reciprocal order-two Bessel weight is square integrable: the decay exponent `4`
strictly exceeds the dimension `3`. -/
theorem memLp_inverse_bessel_two :
    MemLp (fun ξ : X ↦ (1 + ‖ξ‖ ^ 2)⁻¹) 2 (volume : Measure X) := by
  have hm : Measurable (fun ξ : X ↦ (1 + ‖ξ‖ ^ 2)⁻¹) := by fun_prop
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
  have hdim : (Module.finrank ℝ X : ℝ) < 4 := by norm_num [X, I3]
  apply (integrable_rpow_neg_one_add_norm_sq (μ := volume) hdim).congr
  filter_upwards with ξ
  rw [show -(4 : ℝ) / 2 = -(2 : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_two,
    inv_pow]

/-- A single spatial constant, independent of the field, the point, and time. -/
def h2EmbeddingConstant : ℝ≥0∞ := eLpNorm (fun ξ : X ↦ (1 + ‖ξ‖ ^ 2)⁻¹) 2 volume

/-- The constant in the embedding estimate is finite. -/
theorem h2EmbeddingConstant_lt_top : h2EmbeddingConstant < ∞ :=
  memLp_inverse_bessel_two.eLpNorm_lt_top

/-- Weighted Cauchy–Schwarz controls the frequency `L¹` norm by the Bessel `H²` norm. -/
theorem spectral_l1_le_bessel_two (G : X → ℂ) :
    eLpNorm G 1 volume ≤
      h2EmbeddingConstant * eLpNorm (fun ξ ↦ (1 + ‖ξ‖ ^ 2) • G ξ) 2 volume := by
  let w : X → ℝ := fun ξ ↦ (1 + ‖ξ‖ ^ 2)⁻¹
  let H : X → ℂ := fun ξ ↦ (1 + ‖ξ‖ ^ 2) • G ξ
  have h : w • H = G := by
    funext ξ
    change (1 + ‖ξ‖ ^ 2)⁻¹ • ((1 + ‖ξ‖ ^ 2) • G ξ) = G ξ
    rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  calc eLpNorm G 1 volume = eLpNorm (w • H) 1 volume := by rw [h]
    _ ≤ eLpNorm w 2 volume * eLpNorm H 2 volume :=
      eLpNorm_smul_le_mul_eLpNorm_of_pos (by norm_num)

/-- The library's squared Bessel weight is bounded by Zhu's exact `H²` Fourier weight. -/
theorem bessel_two_sq_le_sobolevWeight (ξ : X) :
    ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ 2) ≤ sobolevWeight 2 0 ξ := by
  have hr : 2 * ‖ξ‖ ≤ absDSymbol ξ :=
    mul_le_mul_of_nonneg_right (by linarith [Real.two_le_pi] : (2 : ℝ) ≤ 2 * Real.pi)
      (norm_nonneg ξ)
  have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * ‖ξ‖) hr 2
  have hξ : ‖ξ‖ ≤ absDSymbol ξ := by linarith [norm_nonneg ξ]
  have h4 := pow_le_pow_left₀ (norm_nonneg ξ) hξ 4
  rw [show sobolevWeight 2 0 ξ = ENNReal.ofReal (1 + absDSymbol ξ ^ 2 + absDSymbol ξ ^ 4) by
    simp [sobolevWeight, Finset.sum_range_succ]]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [sq_nonneg ‖ξ‖]

/-- An `L¹` spectral bound in Zhu's weight. The statement also allows a divergent `H²` integral;
when it is finite, both sides are genuine finite norms. -/
theorem spectral_l1_le_h2 {G : X → ℂ} (hG : AEStronglyMeasurable G volume) :
    eLpNorm G 1 volume ≤ h2EmbeddingConstant *
      (∫⁻ ξ : X, sobolevWeight 2 0 ξ * ENNReal.ofReal (‖G ξ‖ ^ 2)) ^ (1 / 2 : ℝ) := by
  apply (spectral_l1_le_bessel_two G).trans
  refine mul_le_mul' le_rfl ?_
  have hW : Measurable (fun ξ : X ↦ 1 + ‖ξ‖ ^ 2) := by fun_prop
  have hWG : AEStronglyMeasurable (fun ξ ↦ (1 + ‖ξ‖ ^ 2) • G ξ) volume :=
    hW.aestronglyMeasurable.smul hG
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) (by norm_num) hWG]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  apply lintegral_mono
  intro ξ
  change ‖(1 + ‖ξ‖ ^ 2) • G ξ‖ₑ ^ 2 ≤ sobolevWeight 2 0 ξ * ENNReal.ofReal (‖G ξ‖ ^ 2)
  rw [← ofReal_norm ((1 + ‖ξ‖ ^ 2) • G ξ), norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), ← ENNReal.ofReal_pow (by positivity), mul_pow,
    ENNReal.ofReal_mul (sq_nonneg _)]
  exact mul_le_mul' (bessel_two_sq_le_sobolevWeight ξ) le_rfl

/-- Pointwise three-dimensional `H² → L∞` on the Schwartz class. The same finite constant works
for every Schwartz function and every point; the right side uses Zhu's full `H²` weight. -/
theorem schwartz_eNorm_le_h2 (f : 𝓢(X, ℂ)) (x : X) :
    ‖f x‖ₑ ≤ h2EmbeddingConstant *
      (∫⁻ ξ : X, sobolevWeight 2 0 ξ * ENNReal.ofReal (‖𝓕 f ξ‖ ^ 2)) ^ (1 / 2 : ℝ) := by
  have h := SchwartzMap.norm_fourier_apply_le_toLp_one (𝓕 f) (-x)
  change ‖(𝓕⁻ (𝓕 f)) x‖ ≤ ‖(𝓕 f).toLp 1 volume‖ at h
  rw [fourierInv_fourier_eq] at h
  apply (eNorm_le_iff_norm_le.mpr h).trans
  rw [SchwartzMap.toLp, Lp.eNorm_toLp]
  exact spectral_l1_le_h2 (𝓕 f).continuous.aestronglyMeasurable

private theorem integral_fourierInv_test_smul (ψ : 𝓢(X, ℂ)) {g : X → ℂ} (hg : Integrable g) :
    (∫ ξ, (𝓕⁻ ψ) ξ • g ξ) = ∫ x, ψ x • (𝓕⁻ g) x := by
  have hL : Continuous (fun p : X × X ↦ (-innerₗ X) p.1 p.2) := continuous_inner.neg
  have hflip : (-innerₗ X).flip = -(innerₗ X) := by
    ext x y
    change -inner ℝ y x = -inner ℝ x y
    rw [real_inner_comm]
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := -innerₗ X) (μ := volume) (ν := volume) Real.continuous_fourierChar hL ψ.integrable hg
  rw [hflip] at h
  simpa only [SchwartzMap.fourierInv_coe] using! h

/-- For `L²` frequencies which are also `L¹`, the inverse Plancherel representative agrees a.e.
with the continuous inverse Fourier integral. No `L¹` assumption on the physical field is used. -/
theorem pl_inverse_ae_eq_fourierInv {g : L²ₓ} (hg : Integrable (g : X → ℂ)) :
    (⇑(𝓕⁻ g : L²ₓ) : X → ℂ) =ᵐ[volume] 𝓕⁻ (g : X → ℂ) := by
  have hg1 := memLp_one_iff_integrable.mpr hg
  have hc : Continuous (𝓕⁻ (g : X → ℂ)) := by
    rw [← Real.Lp.fourierTransformInv_toLp hg1]
    exact (Real.Lp.fourierTransformInv (hg1.toLp (g : X → ℂ))).continuous
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp (𝓕⁻ g : L²ₓ)).locallyIntegrable (by norm_num))
    hc.locallyIntegrable
  intro φ hφ hφK
  have hψK : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hφK.comp_left rfl
  let ψ : 𝓢(X, ℂ) := hψK.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ)
  have hψ (x : X) : ψ x = (φ x : ℂ) := rfl
  calc (∫ x, φ x • (𝓕⁻ g : L²ₓ) x) = ((𝓕⁻ g : L²ₓ) : 𝓢'(X, ℂ)) ψ := by
         simp only [Lp.toTemperedDistribution_apply, hψ, Complex.real_smul, smul_eq_mul]
    _ = (g : 𝓢'(X, ℂ)) (𝓕⁻ ψ) := by rw [← Lp.fourierInv_toTemperedDistribution_eq]; rfl
    _ = ∫ x, ψ x • (𝓕⁻ (g : X → ℂ)) x := by
         rw [Lp.toTemperedDistribution_apply, integral_fourierInv_test_smul ψ hg]
    _ = ∫ x, φ x • (𝓕⁻ (g : X → ℂ)) x := by simp only [hψ, Complex.real_smul, smul_eq_mul]
  rfl

private theorem inverse_eNorm_le_l1 {G : X → ℂ} (hG : MemLp G 1 volume) (x : X) :
    ‖(𝓕⁻ G) x‖ₑ ≤ eLpNorm G 1 volume := by
  rw [← Lp.eNorm_toLp hG, eNorm_le_iff_norm_le, Real.fourierInv_eq_fourier_neg]
  apply (Real.norm_fourier_le_integral_norm G (-x)).trans_eq
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [hG.coeFn_toLp] with ξ hξ
  simp only [hξ]

/-- Full `L²`-based embedding in the essential-supremum sense. For a rough input only a.e.
values are controlled. The Plancherel spectrum, not a potentially divergent Fourier integral
of the physical field, occurs on the right. -/
theorem eLpNorm_top_le_fourier_h2 (f : L²ₓ) :
    eLpNorm (f : X → ℂ) ∞ volume ≤ h2EmbeddingConstant *
      (∫⁻ ξ : X, sobolevWeight 2 0 ξ * ENNReal.ofReal (‖(𝓕 f : L²ₓ) ξ‖ ^ 2)) ^ (1 / 2 : ℝ) := by
  have h1 := spectral_l1_le_h2 (Lp.aestronglyMeasurable (𝓕 f : L²ₓ))
  apply le_trans _ h1
  by_cases h : eLpNorm (⇑(𝓕 f : L²ₓ) : X → ℂ) 1 volume = ∞
  · rw [h]; exact le_top
  have hG : MemLp (⇑(𝓕 f : L²ₓ) : X → ℂ) 1 volume := lt_top_iff_ne_top.mpr h
  have heq := pl_inverse_ae_eq_fourierInv (g := 𝓕 f) (memLp_one_iff_integrable.mp hG)
  rw [fourierInv_fourier_eq] at heq
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
  apply eLpNormEssSup_le_of_ae_eNorm_bound
  filter_upwards [heq] with x hx
  rw [hx]
  exact inverse_eNorm_le_l1 hG x

/-- The scalar embedding for the actual project representative `fourierCoord`. -/
theorem scalar_eLpNorm_top_le_h2 (f : Scalar) (hf : ScalarL2 f) :
    eLpNorm f ∞ volume ≤ h2EmbeddingConstant *
      (∫⁻ ξ : X, sobolevWeight 2 0 ξ * ENNReal.ofReal (‖fourierCoord f ξ‖ ^ 2)) ^ (1 / 2 : ℝ) := by
  have hfc : MemLp (fun x ↦ (f x : ℂ)) 2 (volume : Measure X) := hf
  have hmeas : AEStronglyMeasurable f volume :=
    Complex.continuous_re.comp_aestronglyMeasurable hfc.aestronglyMeasurable
  have hc : eLpNorm f ∞ volume = eLpNorm (fun x ↦ (f x : ℂ)) ∞ volume :=
    eLpNorm_congr_norm_ae hmeas hfc.aestronglyMeasurable
      (.of_forall fun x ↦ (Complex.norm_real (f x)).symm)
  have h := eLpNorm_top_le_fourier_h2 (hfc.toLp (fun x ↦ (f x : ℂ)))
  have hspec : (𝓕 (hfc.toLp (fun x ↦ (f x : ℂ))) : L²ₓ) = fourierCoordL2 f hf := rfl
  rw [eLpNorm_congr_ae hfc.coeFn_toLp, ← hc, hspec] at h
  simpa only [fourierCoord, dite_eq_left hf] using h

private theorem h2_component_le_spectrumIntegral {ι : Type*} [Fintype ι]
    (F : X → ι → ℂ) (i : ι) :
    (∫⁻ ξ : X, sobolevWeight 2 0 ξ * ENNReal.ofReal (‖F ξ i‖ ^ 2)) ≤ spectrumIntegral 2 0 F := by
  classical
  apply lintegral_mono
  intro ξ
  exact mul_le_mul' le_rfl (Finset.single_le_sum (f := fun j ↦ ENNReal.ofReal (‖F ξ j‖ ^ 2))
    (fun _ _ ↦ bot_le) (Finset.mem_univ i))

/-- The velocity energy bounds the essential supremum of each physical component. -/
theorem vector_coord_eLpNorm_top_le_h2 (u : Vector) (hu : VelocityL2 u) (i : I3) :
    eLpNorm (fun x ↦ u x i) ∞ volume ≤
      h2EmbeddingConstant * (vectorSobolevSq 2 0 u) ^ (1 / 2 : ℝ) := by
  rw [vectorSobolevSq, ite_eq_left hu]
  refine (scalar_eLpNorm_top_le_h2 _ (hu i)).trans (mul_le_mul' le_rfl ?_)
  exact ENNReal.rpow_le_rpow (h2_component_le_spectrumIntegral (vectorSpectrum u) i) (by norm_num)

/-- The Frobenius-component energy bounds each stress entry, without symmetry. -/
theorem tensor_coord_eLpNorm_top_le_h2 (τ : Tensor) (hτ : StressL2 τ) (i j : I3) :
    eLpNorm (fun x ↦ τ x i j) ∞ volume ≤
      h2EmbeddingConstant * (tensorSobolevSq 2 0 τ) ^ (1 / 2 : ℝ) := by
  rw [tensorSobolevSq, ite_eq_left hτ]
  refine (scalar_eLpNorm_top_le_h2 _ (hτ i j)).trans (mul_le_mul' le_rfl ?_)
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  exact h2_component_le_spectrumIntegral (fun ξ (p : I3 × I3) ↦ tensorSpectrum τ ξ p.1 p.2) (i, j)

/-- For a *continuous* representative, an essential-supremum bound controls every spatial point.
This upgrade must not be applied to arbitrary representatives of Sobolev classes. -/
theorem eNorm_apply_le_eLpNorm_top_of_continuous {f : Scalar} (hf : Continuous f) (x : X) :
    ‖f x‖ₑ ≤ eLpNorm f ∞ volume := by
  have hclip : (fun y ↦ min ‖f y‖ₑ (eLpNorm f ∞ volume)) =ᵐ[volume] (fun y ↦ ‖f y‖ₑ) :=
    (eNorm_ae_le_eLpNormEssSup f volume).mono fun _ h ↦
      min_eq_left (h.trans eLpNormEssSup_le_eLpNorm_top)
  have h := (Continuous.ae_eq_iff_eq volume (hf.eNorm.min continuous_const) hf.eNorm).mp hclip
  exact min_eq_left_iff.mp (congrFun h x)

end OldroydB
