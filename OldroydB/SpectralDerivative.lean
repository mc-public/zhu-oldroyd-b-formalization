module

public import OldroydB.SpectralSobolev
public import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Ring

/-! # Weak derivatives and the Plancherel transform on the whole space -/

@[expose] public noncomputable section

namespace OldroydB

open MeasureTheory
open scoped ContDiff FourierTransform SchwartzMap LineDeriv

/-- Complex scalar Plancherel space on the spatial domain. -/
abbrev ComplexL2 := Lp ℂ 2 (volume : Measure X)

/-- An actual `L²` scalar field, embedded as a tempered distribution. -/
def scalarDistribution (f : Scalar) (hf : ScalarL2 f) : 𝓢'(X, ℂ) :=
  (hf.toLp (fun x ↦ (f x : ℂ)) : ComplexL2)

private theorem locallyIntegrable_mul_complexL2 (f : ComplexL2) {a : X → ℂ}
    (ha : Continuous a) : LocallyIntegrable (fun x ↦ a x * f x) (volume : Measure X) := by
  have hf : LocallyIntegrable (f : X → ℂ) volume := (Lp.memLp f).locallyIntegrable (by norm_num)
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨C, hC⟩ := hK.bddAbove_image (ha.norm.continuousOn)
  have hfK : Integrable (f : X → ℂ) (volume.restrict K) := hf.integrableOn_isCompact hK
  refine (hfK.norm.const_mul C).mono'
    (ha.aestronglyMeasurable.mul hfK.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  exact (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right (hC ⟨x, hx, rfl⟩) (norm_nonneg _))

/-- If multiplication by a temperate symbol yields an `L²` distribution, its representative
is the pointwise product almost everywhere. No boundedness of the symbol is required. -/
theorem l2_smulLeftCLM_iff (f g : ComplexL2) {a : X → ℂ}
    (ha : a.HasTemperateGrowth) :
    (g : 𝓢'(X, ℂ)) = TemperedDistribution.smulLeftCLM ℂ a (f : 𝓢'(X, ℂ)) ↔
      ∀ᵐ x ∂(volume : Measure X), g x = a x * f x := by
  constructor
  · intro h
    have hg : LocallyIntegrable (g : X → ℂ) volume := (Lp.memLp g).locallyIntegrable (by norm_num)
    refine ae_eq_of_integral_contDiff_smul_eq hg
      (locallyIntegrable_mul_complexL2 f ha.1.continuous) ?_
    intro φ hφ hφK
    have hψK : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hφK.comp_left rfl
    have hψD : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := Complex.ofRealCLM.contDiff.comp hφ
    let ψ : 𝓢(X, ℂ) := hψK.toSchwartzMap hψD
    have hψ (x : X) : ψ x = (φ x : ℂ) := rfl
    calc
      (∫ x, φ x • g x) = (g : 𝓢'(X, ℂ)) ψ := by
        simp only [Lp.toTemperedDistribution_apply, hψ, Complex.real_smul, smul_eq_mul]
      _ = ∫ x, φ x • (a x * f x) := by
        rw [h, TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x ↦ by
          change (SchwartzMap.smulLeftCLM ℂ a ψ) x • f x = φ x • (a x * f x)
          rw [SchwartzMap.smulLeftCLM_apply_apply ha, hψ, Complex.real_smul]
          simp only [smul_eq_mul]
          ring
  · intro h
    ext1 ψ
    simp only [Lp.toTemperedDistribution_apply, TemperedDistribution.smulLeftCLM_apply_apply]
    apply integral_congr_ae
    filter_upwards [h] with x hx
    rw [hx, SchwartzMap.smulLeftCLM_apply_apply ha]
    simp only [smul_eq_mul]
    ring

/-- Weak directional differentiation in the `L²` domain corresponds exactly to Fourier
multiplication by `2πi ⟪ξ,m⟫` (distribution equality on one side, a.e. equality on the other). -/
theorem l2_lineDeriv_iff (m : X) (f g : ComplexL2) :
    ∂_{m} (f : 𝓢'(X, ℂ)) = (g : 𝓢'(X, ℂ)) ↔
      ∀ᵐ ξ ∂(volume : Measure X),
        (𝓕 g) ξ = (2 * (Real.pi : ℂ) * Complex.I) * (inner ℝ ξ m : ℂ) * (𝓕 f) ξ := by
  let a : X → ℂ := fun ξ ↦ (inner ℝ ξ m : ℂ)
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have ha : a.HasTemperateGrowth := by
    dsimp [a]
    fun_prop
  have hb : (c • a).HasTemperateGrowth := Function.HasTemperateGrowth.smul
    (Function.HasTemperateGrowth.const c) ha
  have hsym : 𝓕 (∂_{m} (f : 𝓢'(X, ℂ))) =
      TemperedDistribution.smulLeftCLM ℂ (c • a) ((𝓕 f : ComplexL2) : 𝓢'(X, ℂ)) := by
    rw [TemperedDistribution.fourier_lineDerivOp_eq, Lp.fourier_toTemperedDistribution_eq,
      TemperedDistribution.smulLeftCLM_smul ha]
    rfl
  have hiff := l2_smulLeftCLM_iff (𝓕 f) (𝓕 g) hb
  change (∂_{m} (f : 𝓢'(X, ℂ)) = (g : 𝓢'(X, ℂ))) ↔
    ∀ᵐ ξ ∂(volume : Measure X), (𝓕 g) ξ = (c • a) ξ * (𝓕 f) ξ
  constructor
  · intro h
    apply hiff.mp
    rw [← Lp.fourier_toTemperedDistribution_eq, ← h, hsym]
  · intro h
    have h' := (hiff.mpr h).symm
    have heq : 𝓕 (∂_{m} (f : 𝓢'(X, ℂ))) = 𝓕 (g : 𝓢'(X, ℂ)) := by
      rw [hsym, Lp.fourier_toTemperedDistribution_eq]
      exact h'
    simpa only [FourierTransform.fourierInv_fourier_eq] using
      congrArg (fun u : 𝓢'(X, ℂ) ↦ 𝓕⁻ u) heq

/-- Test a real scalar `L²` field by a complex Schwartz function. -/
theorem scalarDistribution_apply (f : Scalar) (hf : ScalarL2 f) (φ : 𝓢(X, ℂ)) :
    scalarDistribution f hf φ = ∫ x, φ x * (f x : ℂ) := by
  rw [scalarDistribution, Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp hf] with x hx
  simp only [hx, smul_eq_mul]

/-- Specialization of the weak derivative multiplier to the spatial coordinate `i`. -/
theorem scalarDistribution_partial_iff (i : I3) {f g : Scalar} (hf : ScalarL2 f) (hg : ScalarL2 g) :
    ∂_{e i} (scalarDistribution f hf) = scalarDistribution g hg ↔
      ∀ᵐ ξ ∂(volume : Measure X),
        fourierCoord g ξ = (2 * (Real.pi : ℂ) * Complex.I) * (ξ i : ℂ) * fourierCoord f ξ := by
  have he (ξ : X) : inner ℝ ξ (e i) = ξ i := by
    simp [e, EuclideanSpace.inner_single_right]
  have hpartial := l2_lineDeriv_iff (e i) (hf.toLp _) (hg.toLp _)
  change ∂_{e i} (scalarDistribution f hf) = scalarDistribution g hg ↔
    ∀ᵐ ξ ∂(volume : Measure X), fourierCoordL2 g hg ξ =
      (2 * (Real.pi : ℂ) * Complex.I) * (inner ℝ ξ (e i) : ℂ) * fourierCoordL2 f hf ξ at hpartial
  simpa only [fourierCoord_eq_coe hf, fourierCoord_eq_coe hg, he] using hpartial

/-- Integration by parts against a Schwartz test, assuming integrability of the tested
classical derivative, not global `L²` integrability of that derivative. -/
theorem scalarDistribution_partial_apply (i : I3) {f : Scalar} (hf : ScalarL2 f)
    (h : Differentiable ℝ f) (φ : 𝓢(X, ℂ))
    (hφdx : Integrable (fun x ↦ φ x * (dx i f x : ℂ)) (volume : Measure X)) :
    ∂_{e i} (scalarDistribution f hf) φ = ∫ x, φ x * (dx i f x : ℂ) := by
  let fc : X → ℂ := Complex.ofRealCLM ∘ f
  have hc (x : X) : HasFDerivAt fc (Complex.ofRealCLM.comp (fderiv ℝ f x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (h x).hasFDerivAt
  have he (x : X) : fderiv ℝ fc x (e i) = (dx i f x : ℂ) :=
    congrArg (fun L : X →L[ℝ] ℂ ↦ L (e i)) (hc x).fderiv
  rw [TemperedDistribution.lineDerivOp_apply_apply, scalarDistribution_apply]
  simp only [neg_apply, neg_mul, integral_neg]
  have hφ (x : X) : ∂_{e i} φ x = fderiv ℝ φ x (e i) :=
    SchwartzMap.lineDerivOp_apply_eq_fderiv (e i) φ x
  have hf' : MemLp fc 2 (volume : Measure X) := hf
  have hprod : Integrable (fun x ↦ φ x * fc x) (volume : Measure X) :=
    (φ.memLp 2 volume).integrable_mul hf'
  have hderiv : Integrable (fun x ↦ φ x * fderiv ℝ fc x (e i)) (volume : Measure X) := by
    simpa only [he] using hφdx
  have htest : Integrable (fun x ↦ fderiv ℝ φ x (e i) * fc x) (volume : Measure X) := by
    simp_rw [← hφ]
    exact ((∂_{e i} φ).memLp 2 volume).integrable_mul hf'
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable htest hderiv hprod
    (fun _ _ ↦ φ.differentiableAt) (fun x _ ↦ (hc x).differentiableAt)
  simpa only [← hφ, he, fc, Function.comp_apply, Complex.ofRealCLM_apply] using hibp.symm

/-- Integration by parts identifies the classical and weak derivative in the `L²` domain. -/
theorem scalarDistribution_partial_eq_dx (i : I3) {f : Scalar} (hf : ScalarL2 f)
    (hdf : ScalarL2 (dx i f)) (h : Differentiable ℝ f) :
    ∂_{e i} (scalarDistribution f hf) = scalarDistribution (dx i f) hdf := by
  ext1 φ
  have hdf' : MemLp (fun x ↦ (dx i f x : ℂ)) 2 (volume : Measure X) := hdf
  rw [scalarDistribution_partial_apply i hf h φ ((φ.memLp 2 volume).integrable_mul hdf'),
    scalarDistribution_apply]

/-- Fourier multiplier formula for a classical coordinate partial that belongs to `L²`. -/
theorem fourierCoord_dx (i : I3) {f : Scalar} (hf : ScalarL2 f) (hdf : ScalarL2 (dx i f))
    (h : Differentiable ℝ f) : ∀ᵐ ξ ∂(volume : Measure X),
    fourierCoord (dx i f) ξ = (2 * (Real.pi : ℂ) * Complex.I) * (ξ i : ℂ) * fourierCoord f ξ :=
  (scalarDistribution_partial_iff i hf hdf).mp (scalarDistribution_partial_eq_dx i hf hdf h)

/-- Temperate multiplication preserves an almost-everywhere product identity. The
products need not themselves belong to `L²`. -/
theorem l2_smulLeftCLM_eq_of_ae_eq (f g : ComplexL2) {a b : X → ℂ}
    (ha : a.HasTemperateGrowth) (hb : b.HasTemperateGrowth)
    (h : ∀ᵐ ξ ∂(volume : Measure X), a ξ * f ξ = b ξ * g ξ) :
    TemperedDistribution.smulLeftCLM ℂ a (f : 𝓢'(X, ℂ)) =
      TemperedDistribution.smulLeftCLM ℂ b (g : 𝓢'(X, ℂ)) := by
  ext1 ψ
  simp only [TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [h] with ξ hξ
  rw [SchwartzMap.smulLeftCLM_apply_apply ha, SchwartzMap.smulLeftCLM_apply_apply hb]
  simp only [smul_eq_mul]
  calc
    a ξ * ψ ξ * f ξ = ψ ξ * (a ξ * f ξ) := by ring
    _ = ψ ξ * (b ξ * g ξ) := by rw [hξ]
    _ = b ξ * ψ ξ * g ξ := by ring

private lemma l2_smulLeftCLM_apply_integral (f : ComplexL2) {a : X → ℂ}
    (ha : a.HasTemperateGrowth) (ψ : 𝓢(X, ℂ)) :
    TemperedDistribution.smulLeftCLM ℂ a (f : 𝓢'(X, ℂ)) ψ =
      ∫ x, ψ x * (a x * f x) := by
  rw [TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x ↦ by
    change (SchwartzMap.smulLeftCLM ℂ a ψ) x • f x = ψ x * (a x * f x)
    rw [SchwartzMap.smulLeftCLM_apply_apply ha]
    simp only [smul_eq_mul]
    ring

/-- If two temperate products of `L²` representatives define the same distribution, the
products agree almost everywhere, even if neither product is in `L²`. -/
theorem l2_ae_mul_eq_of_smulLeftCLM_eq (f g : ComplexL2) {a b : X → ℂ}
    (ha : a.HasTemperateGrowth) (hb : b.HasTemperateGrowth)
    (h : TemperedDistribution.smulLeftCLM ℂ a (f : 𝓢'(X, ℂ)) =
      TemperedDistribution.smulLeftCLM ℂ b (g : 𝓢'(X, ℂ))) :
    ∀ᵐ x ∂(volume : Measure X), a x * f x = b x * g x := by
  refine ae_eq_of_integral_contDiff_smul_eq (locallyIntegrable_mul_complexL2 f ha.1.continuous)
    (locallyIntegrable_mul_complexL2 g hb.1.continuous) ?_
  intro χ hχ hχK
  have hψK : HasCompactSupport (Complex.ofRealCLM ∘ χ) := hχK.comp_left rfl
  have hψD : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ χ) := Complex.ofRealCLM.contDiff.comp hχ
  let ψ : 𝓢(X, ℂ) := hψK.toSchwartzMap hψD
  have hψ (x : X) : ψ x = (χ x : ℂ) := rfl
  have hp : TemperedDistribution.smulLeftCLM ℂ a (f : 𝓢'(X, ℂ)) ψ =
      TemperedDistribution.smulLeftCLM ℂ b (g : 𝓢'(X, ℂ)) ψ :=
    congrArg (fun u : 𝓢'(X, ℂ) ↦ u ψ) h
  rw [l2_smulLeftCLM_apply_integral f ha, l2_smulLeftCLM_apply_integral g hb] at hp
  simpa only [hψ, Complex.real_smul] using hp

/-- An almost-everywhere equality of derivative spectra gives equality of the weak
derivatives, without an `L²` hypothesis on either derivative. -/
theorem scalarDistribution_partials_eq_of_fourier (i j : I3) {f g : Scalar}
    (hf : ScalarL2 f) (hg : ScalarL2 g)
    (h : ∀ᵐ ξ ∂(volume : Measure X), (ξ i : ℂ) * fourierCoord f ξ =
      (ξ j : ℂ) * fourierCoord g ξ) :
    ∂_{e i} (scalarDistribution f hf) = ∂_{e j} (scalarDistribution g hg) := by
  have he (k : I3) (ξ : X) : inner ℝ ξ (e k) = ξ k := by
    simp [e, EuclideanSpace.inner_single_right]
  let a : X → ℂ := fun ξ ↦ (inner ℝ ξ (e i) : ℂ)
  let b : X → ℂ := fun ξ ↦ (inner ℝ ξ (e j) : ℂ)
  have ha : a.HasTemperateGrowth := by dsimp [a]; fun_prop
  have hb : b.HasTemperateGrowth := by dsimp [b]; fun_prop
  have hprod : ∀ᵐ ξ ∂(volume : Measure X),
      a ξ * fourierCoordL2 f hf ξ = b ξ * fourierCoordL2 g hg ξ := by
    simpa only [a, b, he, fourierCoord_eq_coe hf, fourierCoord_eq_coe hg] using h
  have hmul := l2_smulLeftCLM_eq_of_ae_eq (fourierCoordL2 f hf) (fourierCoordL2 g hg) ha hb hprod
  have hφ : 𝓕 (∂_{e i} (scalarDistribution f hf)) =
      𝓕 (∂_{e j} (scalarDistribution g hg)) := by
    simp only [scalarDistribution, TemperedDistribution.fourier_lineDerivOp_eq,
      Lp.fourier_toTemperedDistribution_eq]
    change (2 * (Real.pi : ℂ) * Complex.I) •
        TemperedDistribution.smulLeftCLM ℂ a (fourierCoordL2 f hf : 𝓢'(X, ℂ)) =
      (2 * (Real.pi : ℂ) * Complex.I) •
        TemperedDistribution.smulLeftCLM ℂ b (fourierCoordL2 g hg : 𝓢'(X, ℂ))
    rw [hmul]
  simpa only [FourierTransform.fourierInv_fourier_eq] using
    congrArg (fun u : 𝓢'(X, ℂ) ↦ 𝓕⁻ u) hφ

/-- Equality of two weak partials forces equality of their Fourier multipliers almost
 everywhere. This also applies when the weak partials do not belong to `L²`. -/
theorem fourier_cross_of_scalarDistribution_partials_eq (i j : I3) {f g : Scalar}
    (hf : ScalarL2 f) (hg : ScalarL2 g)
    (h : ∂_{e i} (scalarDistribution f hf) = ∂_{e j} (scalarDistribution g hg)) :
    ∀ᵐ ξ ∂(volume : Measure X), (ξ i : ℂ) * fourierCoord f ξ =
      (ξ j : ℂ) * fourierCoord g ξ := by
  let a : X → ℂ := fun ξ ↦ (inner ℝ ξ (e i) : ℂ)
  let b : X → ℂ := fun ξ ↦ (inner ℝ ξ (e j) : ℂ)
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have ha : a.HasTemperateGrowth := by dsimp [a]; fun_prop
  have hb : b.HasTemperateGrowth := by dsimp [b]; fun_prop
  have hc : c ≠ 0 := mul_ne_zero
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hp := congrArg (fun u : 𝓢'(X, ℂ) ↦ 𝓕 u) h
  simp only [scalarDistribution, TemperedDistribution.fourier_lineDerivOp_eq,
    Lp.fourier_toTemperedDistribution_eq] at hp
  change c • TemperedDistribution.smulLeftCLM ℂ a (fourierCoordL2 f hf : 𝓢'(X, ℂ)) =
    c • TemperedDistribution.smulLeftCLM ℂ b (fourierCoordL2 g hg : 𝓢'(X, ℂ)) at hp
  have hmul := congrArg (fun u : 𝓢'(X, ℂ) ↦ c⁻¹ • u) hp
  simp only [smul_smul, inv_mul_cancel₀ hc, one_smul] at hmul
  have hprod := l2_ae_mul_eq_of_smulLeftCLM_eq (fourierCoordL2 f hf) (fourierCoordL2 g hg)
    ha hb hmul
  have he (k : I3) (ξ : X) : inner ℝ ξ (e k) = ξ k := by
    simp [e, EuclideanSpace.inner_single_right]
  simpa only [a, b, he, fourierCoord_eq_coe hf, fourierCoord_eq_coe hg] using hprod

/-- A continuous classical partial derivative is determined pointwise by its distribution.
The proof only tests on compact support, so the derivatives need not belong to `L²`. -/
theorem eq_dx_of_scalarDistribution_partials_eq (i j : I3) {f g : Scalar}
    (hf : ScalarL2 f) (hg : ScalarL2 g) (hfs : ContDiff ℝ 1 f) (hgs : ContDiff ℝ 1 g)
    (h : ∂_{e i} (scalarDistribution f hf) = ∂_{e j} (scalarDistribution g hg)) :
    dx i f = dx j g := by
  have hfc : Continuous (dx i f) := (hfs.continuous_fderiv_apply (by norm_num)).comp
    (continuous_id.prodMk (show Continuous (fun _ : X ↦ e i) from continuous_const))
  have hgc : Continuous (dx j g) := (hgs.continuous_fderiv_apply (by norm_num)).comp
    (continuous_id.prodMk (show Continuous (fun _ : X ↦ e j) from continuous_const))
  have hfl : LocallyIntegrable (fun x ↦ (dx i f x : ℂ)) (volume : Measure X) :=
    (Complex.ofRealCLM.continuous.comp hfc).locallyIntegrable
  have hgl : LocallyIntegrable (fun x ↦ (dx j g x : ℂ)) (volume : Measure X) :=
    (Complex.ofRealCLM.continuous.comp hgc).locallyIntegrable
  have hAE : (fun x ↦ (dx i f x : ℂ)) =ᵐ[(volume : Measure X)] (fun x ↦ (dx j g x : ℂ)) := by
    refine ae_eq_of_integral_contDiff_smul_eq hfl hgl ?_
    intro χ hχ hχK
    have hψK : HasCompactSupport (Complex.ofRealCLM ∘ χ) := hχK.comp_left rfl
    have hψD : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ χ) := Complex.ofRealCLM.contDiff.comp hχ
    let ψ : 𝓢(X, ℂ) := hψK.toSchwartzMap hψD
    have hψ (x : X) : ψ x = (χ x : ℂ) := rfl
    have hfψ : Integrable (fun x ↦ ψ x * (dx i f x : ℂ)) (volume : Measure X) :=
      hfl.integrable_smul_left_of_hasCompactSupport hψD.continuous hψK
    have hgψ : Integrable (fun x ↦ ψ x * (dx j g x : ℂ)) (volume : Measure X) :=
      hgl.integrable_smul_left_of_hasCompactSupport hψD.continuous hψK
    have hp : (∂_{e i} (scalarDistribution f hf)) ψ = (∂_{e j} (scalarDistribution g hg)) ψ :=
      congrArg (fun u : 𝓢'(X, ℂ) ↦ u ψ) h
    rw [scalarDistribution_partial_apply i hf (hfs.differentiable (by norm_num)) ψ hfψ,
      scalarDistribution_partial_apply j hg (hgs.differentiable (by norm_num)) ψ hgψ] at hp
    simpa only [Complex.real_smul, hψ] using hp
  exact (Continuous.ae_eq_iff_eq (volume : Measure X) hfc hgc).mp
    (hAE.mono fun _ hx ↦ Complex.ofReal_inj.mp hx)

end OldroydB
