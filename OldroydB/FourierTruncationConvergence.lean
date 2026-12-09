module

public import OldroydB.FourierTruncation

/-! # Nesting and band-limiting of frequency truncations

For `R ≤ R'` the truncation at `R'` leaves a spectrum already supported in the ball of
radius `R` unchanged, and the spatial truncation at `R'` fixes the one at `R`. These are
the monotonicity facts needed to compare Friedrichs truncations at different radii; the
strong `L²` convergence `R → ∞` is not asserted here. -/

@[expose] public noncomputable section

namespace OldroydB

open MeasureTheory Filter
open scoped FourierTransform ENNReal Topology

/-- Closed frequency balls are nested. -/
lemma freqBall_subset {R R' : ℝ} (h : R ≤ R') : freqBall R ⊆ freqBall R' :=
  Metric.closedBall_subset_closedBall h

/-- Truncating again at a larger radius changes nothing. -/
theorem freqTrunc_superset {R R' : ℝ} (h : R ≤ R') (g : ComplexL2) :
    freqTrunc R' (freqTrunc R g) = freqTrunc R g := by
  apply Lp.ext
  filter_upwards [freqTrunc_apply_ae R' (freqTrunc R g), freqTrunc_apply_ae R g] with x h1 h2
  rw [h1]
  by_cases hx : x ∈ freqBall R
  · rw [Set.indicator_of_mem (freqBall_subset h hx)]
  · have hval : (freqTrunc R g : X → ℂ) x = 0 := by
      rw [h2]
      simp [Set.indicator, hx]
    rw [hval]
    simp [Set.indicator, hval]

/-- Truncating first at a larger radius and then at a smaller one keeps the smaller band. -/
theorem freqTrunc_band {R R' : ℝ} (h : R ≤ R') (g : ComplexL2) :
    freqTrunc R (freqTrunc R' g) = freqTrunc R g := by
  apply Lp.ext
  filter_upwards [freqTrunc_apply_ae R (freqTrunc R' g), freqTrunc_apply_ae R' g,
    freqTrunc_apply_ae R g] with x h1 h2 h3
  rw [h1]
  by_cases hx : x ∈ freqBall R
  · have hx' : x ∈ freqBall R' := freqBall_subset h hx
    rw [Set.indicator_of_mem hx, h2, h3, Set.indicator_of_mem hx', Set.indicator_of_mem hx]
  · have hL : (freqBall R).indicator ⇑(freqTrunc R' g) x = 0 := by
      simp [Set.indicator, hx]
    have hR : (freqTrunc R g : X → ℂ) x = 0 := by
      rw [h3]
      simp [Set.indicator, hx]
    rw [hL, hR]

/-- The spectrum of a spatial truncation is band-limited to its ball. -/
theorem fourier_spatialTrunc_band {R R' : ℝ} (h : R ≤ R') (f : ComplexL2) :
    freqTrunc R' (𝓕 (spatialTrunc R f)) = 𝓕 (spatialTrunc R f) := by
  rw [fourier_spatialTrunc, freqTrunc_superset h]

/-- A larger spatial truncation leaves a smaller one unchanged. -/
theorem spatialTrunc_superset {R R' : ℝ} (h : R ≤ R') (f : ComplexL2) :
    spatialTrunc R' (spatialTrunc R f) = spatialTrunc R f := by
  calc spatialTrunc R' (spatialTrunc R f)
      = 𝓕⁻ (freqTrunc R' (𝓕 (spatialTrunc R f))) := rfl
    _ = 𝓕⁻ (𝓕 (spatialTrunc R f)) := by rw [fourier_spatialTrunc_band h]
    _ = 𝓕⁻ (freqTrunc R (𝓕 f)) := by rw [fourier_spatialTrunc]
    _ = spatialTrunc R f := rfl

/-- The `L²` density `‖g‖²` of the frequency tail measure. -/
def specDensity (g : ComplexL2) : X → ENNReal := fun ξ => ENNReal.ofReal (‖g ξ‖ ^ 2)

/-- The finite measure with density `‖g‖²`; the tail `specMeasure g (freqBall R)ᶜ` is the
squared `L²` mass of `g` outside the frequency ball. -/
def specMeasure (g : ComplexL2) : Measure X := volume.withDensity (specDensity g)

/-- The density is the `ℝ≥0∞`-valued squared norm. -/
lemma specDensity_eq (g : ComplexL2) (ξ : X) :
    specDensity g ξ = ‖g ξ‖ₑ ^ (2 : ℝ) := by
  rw [specDensity, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
    ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg (g ξ))]

/-- Values of the tail measure on measurable sets are `L¹` integrals of the density. -/
lemma specMeasure_apply (g : ComplexL2) {s : Set X} (hs : MeasurableSet s) :
    specMeasure g s = ∫⁻ ξ in s, specDensity g ξ :=
  withDensity_apply (specDensity g) hs

/-- The tail measure is the square of the `L²` norm of `g` restricted to the set. -/
theorem specMeasure_eq_eLpNorm_sq (g : ComplexL2) {s : Set X} (hs : MeasurableSet s) :
    specMeasure g s = eLpNorm (⇑g) 2 (volume.restrict s) ^ (2 : ℝ) := by
  rw [specMeasure_apply g hs]
  have h1 : (∫⁻ ξ in s, specDensity g ξ) = ∫⁻ ξ, ‖g ξ‖ₑ ^ (2 : ℝ) ∂(volume.restrict s) := by
    simp only [specDensity_eq]
  have h2 : (∫⁻ ξ, ‖g ξ‖ₑ ^ (2 : ℝ) ∂(volume.restrict s))
      = eLpNorm' (⇑g) 2 (volume.restrict s) ^ (2 : ℝ) :=
    lintegral_rpow_eNorm_eq_rpow_eLpNorm' (by norm_num : (0 : ℝ) < 2)
  rw [h1, h2]
  have hmeas : AEStronglyMeasurable (⇑g) (volume.restrict s) :=
    (MemLp.restrict s (Lp.memLp g)).aestronglyMeasurable
  have h3 : eLpNorm' (⇑g) 2 (volume.restrict s) = eLpNorm (⇑g) 2 (volume.restrict s) := by
    rw [eLpNorm_eq_eLpNorm' (p := 2) (by norm_num) (by norm_num : (2 : ENNReal) ≠ ⊤) hmeas,
      show (2 : ENNReal).toReal = 2 by norm_num]
  rw [h3]

/-- The tail measure is finite, since `g` lies in `L²`. -/
theorem specMeasure_univ_lt_top (g : ComplexL2) : specMeasure g Set.univ < ⊤ := by
  rw [specMeasure_apply g MeasurableSet.univ, Measure.restrict_univ]
  have hone : eLpNorm (⇑g) 2 volume = eLpNorm' (⇑g) ((2 : ENNReal).toReal) volume :=
    eLpNorm_eq_eLpNorm' (p := 2) (by norm_num) (by norm_num) (Lp.memLp g).aestronglyMeasurable
  rw [show (2 : ENNReal).toReal = 2 by norm_num] at hone
  have hne : eLpNorm' (⇑g) 2 volume ≠ ⊤ := by
    rw [← hone]
    exact (memLp_iff.mp (Lp.memLp g)).ne
  calc ∫⁻ ξ, specDensity g ξ = ∫⁻ ξ, ‖g ξ‖ₑ ^ (2 : ℝ) := by
        simp only [specDensity_eq]
    _ = eLpNorm' (⇑g) 2 volume ^ (2 : ℝ) :=
        lintegral_rpow_eNorm_eq_rpow_eLpNorm' (by norm_num : (0 : ℝ) < 2)
    _ < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) hne

/-- The frequency tail of the `L²` density above the ball of radius `R` tends to zero as
`R → ∞`. This is continuity from above for the finite measure `specMeasure g`, using that the
complements of the nested balls decrease to the empty set. -/
theorem specMeasure_freqBall_compl_tendsto_zero (g : ComplexL2) :
    Tendsto (fun R : ℝ => specMeasure g (freqBall R)ᶜ) atTop (𝓝 0) := by
  have hanti : Antitone (fun R : ℝ => (freqBall R)ᶜ) := fun R R' h =>
    Set.compl_subset_compl.mpr (freqBall_subset h)
  have hunion : (⋃ R : ℝ, freqBall R) = Set.univ := by
    rw [Set.iUnion_eq_univ_iff]
    intro x
    exact ⟨‖x‖, by simp [freqBall, Metric.mem_closedBall]⟩
  have hinter : (⋂ R : ℝ, (freqBall R)ᶜ) = ∅ := by
    rw [← Set.compl_iUnion, hunion, Set.compl_univ]
  have hsets : ∀ R : ℝ, NullMeasurableSet (freqBall R)ᶜ (specMeasure g) := fun R =>
    (measurableSet_freqBall R).compl.nullMeasurableSet
  have hfin : ∃ R : ℝ, specMeasure g (freqBall R)ᶜ ≠ ⊤ :=
    ⟨0, ne_of_lt (lt_of_le_of_lt (measure_mono (Set.subset_univ _))
      (specMeasure_univ_lt_top g))⟩
  have h := tendsto_measure_iInter_atTop (μ := specMeasure g) hsets hanti hfin
  rwa [hinter, measure_empty] at h

/-- Square-root identity for natural powers in `ℝ≥0∞`. -/
lemma spec_sq_rpow_half (x : ENNReal) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- Square-root identity for the real exponent `2` in `ℝ≥0∞`. -/
lemma spec_rpow_two_half (x : ENNReal) : (x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_mul]
  norm_num

/-- The `L²` tail of `g` outside the frequency ball tends to zero. -/
theorem tendsto_eLpNorm_freqBall_compl (g : ComplexL2) :
    Tendsto (fun R : ℝ => eLpNorm (⇑g) 2 (volume.restrict (freqBall R)ᶜ)) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp (specMeasure_freqBall_compl_tendsto_zero g))
    (ε ^ 2) (by positivity)
  refine ⟨N, fun R hR => ?_⟩
  have hb : eLpNorm (⇑g) 2 (volume.restrict (freqBall R)ᶜ)
      = (specMeasure g (freqBall R)ᶜ) ^ (1 / 2 : ℝ) := by
    rw [specMeasure_eq_eLpNorm_sq g (measurableSet_freqBall R).compl]
    exact (spec_rpow_two_half _).symm
  rw [hb]
  calc (specMeasure g (freqBall R)ᶜ) ^ (1 / 2 : ℝ)
      ≤ (ε ^ 2) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow (hN R hR) (by norm_num)
    _ = ε := spec_sq_rpow_half ε

/-- The `L²` norm of the difference `freqTrunc R g - g` is the tail norm of `g`. -/
theorem eLpNorm_sub_freqTrunc (R : ℝ) (g : ComplexL2) :
    eLpNorm ((⇑(freqTrunc R g) - ⇑g) : X → ℂ) 2 volume
      = eLpNorm (⇑g) 2 (volume.restrict (freqBall R)ᶜ) := by
  have hae : ((⇑(freqTrunc R g) - ⇑g) : X → ℂ) =ᵐ[volume]
      (-((freqBall R)ᶜ).indicator (⇑g) : X → ℂ) := by
    filter_upwards [freqTrunc_apply_ae R g] with x h2
    rw [Pi.sub_apply, h2]
    by_cases hx : x ∈ freqBall R
    · simp [Set.indicator, hx]
    · simp [Set.indicator, hx]
  rw [eLpNorm_congr_ae hae,
    show eLpNorm (-((freqBall R)ᶜ).indicator (⇑g) : X → ℂ) 2 volume
        = eLpNorm (((freqBall R)ᶜ).indicator (⇑g) : X → ℂ) 2 volume from
      eLpNorm_neg (((freqBall R)ᶜ).indicator (⇑g)) 2 volume,
    eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_freqBall R).compl.nullMeasurableSet]

/-- Frequency truncations converge strongly in `L²` to the identity as `R → ∞`. -/
theorem tendsto_freqTrunc (g : ComplexL2) :
    Tendsto (fun R : ℝ => freqTrunc R g) atTop (𝓝 g) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun R : ℝ => freqTrunc R g) g]
  exact Tendsto.congr' (Filter.Eventually.of_forall fun R => (eLpNorm_sub_freqTrunc R g).symm)
    (tendsto_eLpNorm_freqBall_compl g)

/-- Spatial Friedrichs truncations converge strongly in `L²` to the identity as `R → ∞`. -/
theorem tendsto_spatialTrunc (f : ComplexL2) :
    Tendsto (fun R : ℝ => spatialTrunc R f) atTop (𝓝 f) := by
  have h : Tendsto (fun R : ℝ => 𝓕⁻ (freqTrunc R (𝓕 f))) atTop (𝓝 (𝓕⁻ (𝓕 f))) :=
    ((Lp.fourierTransformₗᵢ X ℂ).symm.continuous.tendsto (𝓕 f)).comp
      (tendsto_freqTrunc (𝓕 f))
  simpa only [spatialTrunc, FourierPair.fourierInv_fourier_eq] using h

end OldroydB
