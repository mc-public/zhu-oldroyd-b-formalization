module

public import OldroydB.SpectralDerivative

/-!
# Plancherel identities for Cartesian derivatives on ℝ³

For a real `L²` field with a real `L²` weak derivative, the squared physical `L²` norm of that
derivative is the integral of `(2π ξᵢ)² |f̂(ξ)|²`. Summing over the orthonormal frame yields the
weight `absDSymbol ξ ^ 2`. The `ScalarL2` hypotheses place every use of the Fourier representative
on its true Plancherel domain. No Fourier `L¹` or Schwartz assumption is made.
-/

public noncomputable section

namespace OldroydB

open MeasureTheory
open scoped BigOperators ENNReal LineDeriv

/-- Scalar Plancherel in squared-energy form, with the norm of the *real* physical field. -/
theorem eLpNorm_two_sq_eq_lintegral_fourierCoord (f : Scalar) (hf : ScalarL2 f) :
    eLpNorm f 2 volume ^ 2 = ∫⁻ ξ, ENNReal.ofReal (‖fourierCoord f ξ‖ ^ 2) := by
  have hcast : MemLp (fun x ↦ (f x : ℂ)) 2 (volume : Measure X) := hf
  have hr : AEStronglyMeasurable f volume :=
    Complex.continuous_re.comp_aestronglyMeasurable hcast.aestronglyMeasurable
  have hnorm : eLpNorm f 2 volume = eLpNorm (fun x ↦ (f x : ℂ)) 2 volume :=
    eLpNorm_congr_norm_ae hr hcast.aestronglyMeasurable
      (.of_forall fun x ↦ (Complex.norm_real (f x)).symm)
  rw [hnorm, ← eLpNorm_fourierCoord f hf]
  simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using
    (eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num)
      (memLp_fourierCoord f).aestronglyMeasurable)

private lemma norm_coordSymbol_mul_sq (a : ℝ) (z : ℂ) :
    ‖(2 * (Real.pi : ℂ) * Complex.I) * (a : ℂ) * z‖ ^ 2 = (2 * Real.pi * a) ^ 2 * ‖z‖ ^ 2 := by
  simp [mul_pow, Real.norm_eq_abs, sq_abs]

private lemma eLpNorm_two_sq_of_coord_multiplier (i : I3) {f g : Scalar} (hg : ScalarL2 g)
    (hm : ∀ᵐ ξ ∂(volume : Measure X), fourierCoord g ξ =
      (2 * (Real.pi : ℂ) * Complex.I) * (ξ i : ℂ) * fourierCoord f ξ) :
    eLpNorm g 2 volume ^ 2 = ∫⁻ ξ, ENNReal.ofReal ((2 * Real.pi * ξ i) ^ 2 *
      ‖fourierCoord f ξ‖ ^ 2) := by
  rw [eLpNorm_two_sq_eq_lintegral_fourierCoord g hg]
  apply lintegral_congr_ae
  filter_upwards [hm] with ξ hξ
  rw [hξ, norm_coordSymbol_mul_sq]

/-- The `i`-th weak derivative has the exact `L²` energy of the `2πiξᵢ` multiplier. -/
theorem eLpNorm_weakPartial_two_sq_eq_lintegral (i : I3) {f g : Scalar}
    (hf : ScalarL2 f) (hg : ScalarL2 g)
    (h : ∂_{e i} (scalarDistribution f hf) = scalarDistribution g hg) :
    eLpNorm g 2 volume ^ 2 = ∫⁻ ξ, ENNReal.ofReal ((2 * Real.pi * ξ i) ^ 2 *
      ‖fourierCoord f ξ‖ ^ 2) :=
  eLpNorm_two_sq_of_coord_multiplier i hg ((scalarDistribution_partial_iff i hf hg).mp h)

/-- The same coordinate identity for a classical partial in `L²`; `f` need only be
Fréchet differentiable, not smooth or compactly supported. -/
theorem eLpNorm_dx_two_sq_eq_lintegral (i : I3) {f : Scalar} (hf : ScalarL2 f)
    (hdf : ScalarL2 (dx i f)) (h : Differentiable ℝ f) :
    eLpNorm (dx i f) 2 volume ^ 2 = ∫⁻ ξ, ENNReal.ofReal ((2 * Real.pi * ξ i) ^ 2 *
      ‖fourierCoord f ξ‖ ^ 2) :=
  eLpNorm_two_sq_of_coord_multiplier i hdf (fourierCoord_dx i hf hdf h)

private lemma sum_coordSymbol_sq (ξ : X) :
    (∑ i : I3, (2 * Real.pi * ξ i) ^ 2) = absDSymbol ξ ^ 2 := by
  simp only [absDSymbol, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]

private lemma sum_coord_lintegral (f : Scalar) :
    (∑ i : I3, ∫⁻ ξ, ENNReal.ofReal ((2 * Real.pi * ξ i) ^ 2 * ‖fourierCoord f ξ‖ ^ 2)) =
      ∫⁻ ξ, ENNReal.ofReal (absDSymbol ξ ^ 2 * ‖fourierCoord f ξ‖ ^ 2) := by
  let w (i : I3) (ξ : X) := ENNReal.ofReal ((2 * Real.pi * ξ i) ^ 2 * ‖fourierCoord f ξ‖ ^ 2)
  have hw (i : I3) : AEMeasurable (w i) volume := by
    have hc : Continuous (fun ξ : X ↦ (2 * Real.pi * ξ i) ^ 2) :=
      (continuous_const.mul (EuclideanSpace.proj i).continuous).pow 2
    have hm := (memLp_fourierCoord f).aemeasurable.norm.pow_const (2 : ℕ)
    exact (hc.aemeasurable.mul hm).ennreal_ofReal
  change (∑ i : I3, ∫⁻ ξ, w i ξ) = _
  rw [← lintegral_finsetSum' Finset.univ (fun i _ ↦ hw i)]
  apply lintegral_congr
  intro ξ
  simp only [w]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)),
    ← Finset.sum_mul, sum_coordSymbol_sq]

/-- For a full weak gradient with `L²` entries, the sum of its energies is the radial
`|D|` energy; no pointwise differentiability of `f` is needed. -/
theorem sum_eLpNorm_weakPartial_two_sq_eq_lintegral_absDSymbol {f : Scalar} (g : I3 → Scalar)
    (hf : ScalarL2 f) (hg : ∀ i, ScalarL2 (g i))
    (h : ∀ i, ∂_{e i} (scalarDistribution f hf) = scalarDistribution (g i) (hg i)) :
    (∑ i : I3, eLpNorm (g i) 2 volume ^ 2) =
      ∫⁻ ξ, ENNReal.ofReal (absDSymbol ξ ^ 2 * ‖fourierCoord f ξ‖ ^ 2) := by
  exact (Finset.sum_congr rfl (fun i _ ↦ eLpNorm_weakPartial_two_sq_eq_lintegral i hf (hg i)
    (h i))).trans (sum_coord_lintegral f)

/-- Summing the three classical derivative energies gives the radial `|D|` energy. -/
theorem sum_eLpNorm_dx_two_sq_eq_lintegral_absDSymbol {f : Scalar} (hf : ScalarL2 f)
    (hdf : ∀ i, ScalarL2 (dx i f)) (h : Differentiable ℝ f) :
    (∑ i : I3, eLpNorm (dx i f) 2 volume ^ 2) =
      ∫⁻ ξ, ENNReal.ofReal (absDSymbol ξ ^ 2 * ‖fourierCoord f ξ‖ ^ 2) := by
  exact (Finset.sum_congr rfl (fun i _ ↦ eLpNorm_dx_two_sq_eq_lintegral i hf (hdf i) h)).trans
    (sum_coord_lintegral f)

private lemma sum_radial_lintegral {ι : Type*} [Fintype ι] (F : ι → Scalar) :
    (∑ a, ∫⁻ ξ, ENNReal.ofReal (absDSymbol ξ ^ 2 * ‖fourierCoord (F a) ξ‖ ^ 2)) =
      spectrumIntegral 0 1 (fun ξ a ↦ fourierCoord (F a) ξ) := by
  let w (a : ι) (ξ : X) := ENNReal.ofReal (absDSymbol ξ ^ 2 * ‖fourierCoord (F a) ξ‖ ^ 2)
  have hw (a : ι) : AEMeasurable (w a) volume := by
    have hc : Continuous (fun ξ : X ↦ absDSymbol ξ ^ 2) :=
      (continuous_const.mul continuous_norm).pow 2
    have hm := (memLp_fourierCoord (F a)).aemeasurable.norm.pow_const (2 : ℕ)
    exact (hc.aemeasurable.mul hm).ennreal_ofReal
  change (∑ a, ∫⁻ ξ, w a ξ) = _
  rw [← lintegral_finsetSum' Finset.univ (fun a _ ↦ hw a)]
  unfold spectrumIntegral
  apply lintegral_congr
  intro ξ
  have hweight : sobolevWeight 0 1 ξ = ENNReal.ofReal (absDSymbol ξ ^ 2) := by simp [sobolevWeight]
  rw [hweight, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.ofReal_mul (sq_nonneg _)

/-- The `k = 0, d = 1` Fourier seminorm of a finite family equals the sum of all its
classical first-derivative energies. -/
theorem spectrumIntegral_zero_one_eq_sum_dx_two_sq {ι : Type*} [Fintype ι] (F : ι → Scalar)
    (hf : ∀ a, ScalarL2 (F a)) (hdf : ∀ a i, ScalarL2 (dx i (F a)))
    (h : ∀ a, Differentiable ℝ (F a)) :
    spectrumIntegral 0 1 (fun ξ a ↦ fourierCoord (F a) ξ) =
      ∑ a, ∑ i : I3, eLpNorm (dx i (F a)) 2 volume ^ 2 := by
  rw [← sum_radial_lintegral F]
  exact Finset.sum_congr rfl fun a _ ↦
    (sum_eLpNorm_dx_two_sq_eq_lintegral_absDSymbol (hf a) (hdf a) (h a)).symm

/-- The `|D|` velocity seminorm is the Cartesian squared norm of the velocity gradient. -/
theorem vectorSobolevSq_zero_one_eq_sum_dx_two_sq (u : Vector) (hu : VelocityL2 u)
    (hdu : ∀ a i, ScalarL2 (dx i (fun x ↦ u x a))) (h : ∀ a, Differentiable ℝ (fun x ↦ u x a)) :
    vectorSobolevSq 0 1 u = ∑ a, ∑ i, eLpNorm (dx i (fun x ↦ u x a)) 2 volume ^ 2 := by
  rw [vectorSobolevSq, ite_eq_left hu]
  exact spectrumIntegral_zero_one_eq_sum_dx_two_sq (fun a x ↦ u x a) hu hdu h

/-- The analogous identity for the nine tensor entries, with the same product index used
by `tensorSobolevSq`; in particular there is no matrix operator norm on the right. -/
theorem tensorSobolevSq_zero_one_eq_sum_dx_two_sq (T : Tensor) (hT : StressL2 T)
    (hdT : ∀ a b i, ScalarL2 (dx i (fun x ↦ T x a b)))
    (h : ∀ a b, Differentiable ℝ (fun x ↦ T x a b)) :
    tensorSobolevSq 0 1 T = ∑ ab : I3 × I3, ∑ i,
      eLpNorm (dx i (fun x ↦ T x ab.1 ab.2)) 2 volume ^ 2 := by
  rw [tensorSobolevSq, ite_eq_left hT]
  exact spectrumIntegral_zero_one_eq_sum_dx_two_sq (fun (ab : I3 × I3) x ↦ T x ab.1 ab.2)
    (fun ab ↦ hT ab.1 ab.2) (fun ab ↦ hdT ab.1 ab.2) (fun ab ↦ h ab.1 ab.2)

end OldroydB
