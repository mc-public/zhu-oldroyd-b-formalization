module

public import OldroydB.Model
public import OldroydB.SpectralDerivative
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The weak curl of an `L²` gradient on compactly supported tests

`gradient_partials_on_compact` states that the two distributional second partials of a `C¹`
scalar field with `L²` gradient agree on every compactly supported Schwartz test. Only the
classical gradient of `p` is used: the derivative is moved from `p` onto the smooth compactly
supported test by integration by parts, and the two orders are identified by symmetry of the
second derivative of the test. Neither `p ∈ L²` nor `p ∈ C²` is required. The density extension
to all tests is not part of this module.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators ContDiff FourierTransform SchwartzMap LineDeriv

namespace OldroydB

/-- Mixed second partials of a `C²` field with values in a real normed space commute. -/
private lemma fderiv_fderiv_comm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : X → F} (hg : ContDiff ℝ 2 g) (p q : I3) (x : X) :
    fderiv ℝ (fun y ↦ fderiv ℝ g y (e p)) x (e q)
      = fderiv ℝ (fun y ↦ fderiv ℝ g y (e q)) x (e p) := by
  have hL : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hs : IsSymmSndFDerivAt ℝ g x := hg.contDiffAt.isSymmSndFDerivAt (by norm_num)
  have key : ∀ a b : I3, fderiv ℝ (fun y ↦ fderiv ℝ g y (e a)) x (e b)
      = fderiv ℝ (fderiv ℝ g) x (e b) (e a) := by
    intro a b
    rw [fderiv_clm_apply hL (differentiableAt_const (e a))]
    simp
  rw [key p q, hs.eq (e q) (e p), ← key q p]

/-- The distributional partial of an `L²` field, tested against a Schwartz function. -/
private lemma lineDeriv_scalarDistribution_apply (k : I3) (f : Scalar) (hf : ScalarL2 f)
    (φ : 𝓢(X, ℂ)) :
    (∂_{e k} (scalarDistribution f hf)) φ = -∫ x, (∂_{e k} φ) x * (f x : ℂ) := by
  rw [TemperedDistribution.lineDerivOp_apply_apply, scalarDistribution_apply]
  simp only [neg_apply, neg_mul, integral_neg]

/-- Integration by parts moves the `l`-derivative off `p` onto the compactly supported test.
Only `ContDiff ℝ 1 p` and continuity of the test's derivatives are used. -/
private lemma integral_lineDeriv_mul_eq (p : Scalar) (hp : ContDiff ℝ 1 p) (k l : I3)
    (φ : 𝓢(X, ℂ)) (hφ : HasCompactSupport (φ : X → ℂ)) :
    (∫ x, (∂_{e k} φ) x * ((dx l p x : ℝ) : ℂ))
      = -∫ x, (fderiv ℝ (fun y ↦ (∂_{e k} φ) y) x (e l)) * ((p x : ℝ) : ℂ) := by
  have hpc_deriv (x : X) :
      HasFDerivAt ((⇑Complex.ofRealCLM) ∘ p) (Complex.ofRealCLM.comp (fderiv ℝ p x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x ((hp.differentiable (by norm_num)) x).hasFDerivAt
  have hpc_apply (x : X) :
      fderiv ℝ ((⇑Complex.ofRealCLM) ∘ p) x (e l) = ((dx l p x : ℝ) : ℂ) := by
    have h := congrArg (fun L : X →L[ℝ] ℂ ↦ L (e l)) (hpc_deriv x).fderiv
    simpa only [ContinuousLinearMap.comp_apply, dx, Complex.ofRealCLM_apply] using h
  have hpc_cont : Continuous ((⇑Complex.ofRealCLM) ∘ p) :=
    Complex.ofRealCLM.continuous.comp hp.continuous
  have hpc_li : LocallyIntegrable ((⇑Complex.ofRealCLM) ∘ p) (volume : Measure X) :=
    hpc_cont.locallyIntegrable
  have hcomp : HasCompactSupport (fun x ↦ (∂_{e k} φ : 𝓢(X, ℂ)) x) :=
    hφ.of_isClosed_subset (isClosed_tsupport _)
      (SchwartzMap.tsupport_lineDerivOp_subset (e k) φ)
  have hcont : Continuous (fun x ↦ (∂_{e k} φ : 𝓢(X, ℂ)) x) := (∂_{e k} φ).continuous
  have hdiff_φ : ∀ x : X, DifferentiableAt ℝ (fun y ↦ (∂_{e k} φ) y) x := fun x ↦
    (((∂_{e k} φ).smooth 1).differentiable (by norm_num)).differentiableAt
  have hdiff_pc : ∀ x : X, DifferentiableAt ℝ ((⇑Complex.ofRealCLM) ∘ p) x := fun x ↦
    (hpc_deriv x).differentiableAt
  have hcontF : Continuous (fun x ↦ fderiv ℝ (fun y ↦ (∂_{e k} φ) y) x (e l)) := by
    have h1 : ContDiff ℝ 1 (fun y ↦ (∂_{e k} φ) y) := (∂_{e k} φ).smooth 1
    have h2 := h1.continuous_fderiv_apply (by norm_num)
    exact h2.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : X ↦ e l))
  have hcompF : HasCompactSupport
      (fun x ↦ fderiv ℝ (fun y ↦ (∂_{e k} φ) y) x (e l)) :=
    hcomp.fderiv_apply (𝕜 := ℝ) (v := e l)
  have hcont_pcderiv : Continuous
      (fun x ↦ fderiv ℝ ((⇑Complex.ofRealCLM) ∘ p) x (e l)) := by
    have h1 : Continuous (fun x ↦ ((dx l p x : ℝ) : ℂ)) :=
      Complex.ofRealCLM.continuous.comp
        ((hp.continuous_fderiv_apply (by norm_num)).comp
          (continuous_id.prodMk (continuous_const : Continuous fun _ : X ↦ e l)))
    exact h1.congr (fun x ↦ (hpc_apply x).symm)
  have hInt1 : Integrable (fun x ↦ fderiv ℝ (fun y ↦ (∂_{e k} φ) y) x (e l)
      * ((p x : ℝ) : ℂ)) := by
    have h := hpc_li.integrable_smul_left_of_hasCompactSupport hcontF hcompF
    simpa only [smul_eq_mul, Function.comp_apply, Complex.ofRealCLM_apply] using h
  have hInt2 : Integrable (fun x ↦ (∂_{e k} φ) x
      * fderiv ℝ ((⇑Complex.ofRealCLM) ∘ p) x (e l)) := by
    have hli : LocallyIntegrable
        (fun x ↦ fderiv ℝ ((⇑Complex.ofRealCLM) ∘ p) x (e l)) (volume : Measure X) :=
      hcont_pcderiv.locallyIntegrable (μ := (volume : Measure X))
    have h := hli.integrable_smul_left_of_hasCompactSupport hcont hcomp
    simpa only [smul_eq_mul] using h
  have hInt3 : Integrable (fun x ↦ (∂_{e k} φ) x * ((p x : ℝ) : ℂ)) := by
    have h := hpc_li.integrable_smul_left_of_hasCompactSupport hcont hcomp
    simpa only [smul_eq_mul, Function.comp_apply, Complex.ofRealCLM_apply] using h
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure X))
    (f := fun x ↦ (∂_{e k} φ) x) (g := (⇑Complex.ofRealCLM) ∘ p) (v := e l)
    hInt1 hInt2 hInt3 (fun x _ ↦ hdiff_φ x) (fun x _ ↦ hdiff_pc x)
  simpa only [hpc_apply, Function.comp_apply, Complex.ofRealCLM_apply] using hibp

/-- The two mixed second partials of a compactly supported `C²` test produce the same
`p`-weighted integral. -/
private lemma integral_fderiv_fderiv_comm (p : Scalar) (i j : I3) (φ : 𝓢(X, ℂ)) :
    (∫ x, (fderiv ℝ (fun y ↦ (∂_{e i} φ) y) x (e j)) * ((p x : ℝ) : ℂ))
      = ∫ x, (fderiv ℝ (fun y ↦ (∂_{e j} φ) y) x (e i)) * ((p x : ℝ) : ℂ) := by
  apply integral_congr_ae
  filter_upwards with x
  have h2i : (fun y ↦ (∂_{e i} φ) y) = fun y ↦ fderiv ℝ (φ : X → ℂ) y (e i) := by
    funext y
    exact SchwartzMap.lineDerivOp_apply_eq_fderiv (e i) φ y
  have h2j : (fun y ↦ (∂_{e j} φ) y) = fun y ↦ fderiv ℝ (φ : X → ℂ) y (e j) := by
    funext y
    exact SchwartzMap.lineDerivOp_apply_eq_fderiv (e j) φ y
  rw [h2i, h2j, fderiv_fderiv_comm ((φ : 𝓢(X, ℂ)).smooth 2) i j x]

/-- Zhu's weak curl identity for `L²` gradients, tested on a compactly supported Schwartz
function. Only `p ∈ C¹` and `∇p ∈ L²` are used. -/
theorem gradient_partials_on_compact (p : Scalar) (hp : ContDiff ℝ 1 p)
    (hgrad : VelocityL2 (gradScalar p)) (i j : I3) (φ : 𝓢(X, ℂ))
    (hφ : HasCompactSupport (φ : X → ℂ)) :
    (∂_{e i} (scalarDistribution (dx j p) (hgrad j))) φ =
      (∂_{e j} (scalarDistribution (dx i p) (hgrad i))) φ := by
  calc (∂_{e i} (scalarDistribution (dx j p) (hgrad j))) φ
      = -∫ x, (∂_{e i} φ) x * ((dx j p x : ℝ) : ℂ) :=
        lineDeriv_scalarDistribution_apply i (dx j p) (hgrad j) φ
    _ = -(-∫ x, (fderiv ℝ (fun y ↦ (∂_{e i} φ) y) x (e j))
          * ((p x : ℝ) : ℂ)) := by
        rw [integral_lineDeriv_mul_eq p hp i j φ hφ]
    _ = ∫ x, (fderiv ℝ (fun y ↦ (∂_{e i} φ) y) x (e j)) * ((p x : ℝ) : ℂ) := by
        rw [neg_neg]
    _ = ∫ x, (fderiv ℝ (fun y ↦ (∂_{e j} φ) y) x (e i)) * ((p x : ℝ) : ℂ) :=
        integral_fderiv_fderiv_comm p i j φ
    _ = -∫ x, (∂_{e j} φ) x * ((dx i p x : ℝ) : ℂ) := by
        have h := integral_lineDeriv_mul_eq p hp j i φ hφ
        rw [h, neg_neg]
    _ = (∂_{e j} (scalarDistribution (dx i p) (hgrad i))) φ :=
        (lineDeriv_scalarDistribution_apply j (dx i p) (hgrad i) φ).symm

end OldroydB
