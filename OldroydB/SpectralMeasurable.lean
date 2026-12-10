module

public import OldroydB.SpectralSobolev

/-!
# Almost-everywhere measurability of the Fourier energy densities

For B04 the frequency integrals of `OldroydB.Energy` are tested through the componentwise
squared densities `ξ ↦ ∑ i, ENNReal.ofReal (‖F ξ i‖ ^ 2)`, where `F` is the vector, tensor
or projected-divergence spectrum. Every component of those spectra is (a.e. equal to) the
Plancherel representative `fourierCoord`, which is `L²` by `OldroydB.memLp_fourierCoord`
and hence `AEMeasurable`. Since all index sets are finite, the densities themselves are
`AEMeasurable`, with no additional hypothesis on the field.

The tensor spectrum is used in `OldroydB.tensorSobolevSq` both through the product index
type `I3 × I3` and through nested sums `∑ i, ∑ j`. The generic lemma
`sum_prod_eq_sum_sum` identifies the two summations, and the measurability statements are
provided for both index conventions. No regularity, integrability, or nonzero-frequency
assumption is introduced.
-/

public section

namespace OldroydB

open MeasureTheory
open scoped BigOperators

/-- Componentwise measurability of `fourierCoord`, inherited from its `L²` membership. -/
lemma aemeasurable_fourierCoord (f : Scalar) : AEMeasurable (fourierCoord f) volume :=
  (memLp_fourierCoord f).aemeasurable

/-- A finite sum of squared component densities is `AEMeasurable` as soon as every
component is. This is the form consumed by `sobolevWeight`-weighted frequency integrals. -/
lemma aemeasurable_norm_sq_ofReal_sum {ι : Type*} [Fintype ι] {F : X → ι → ℂ}
    (hF : ∀ i, AEMeasurable (fun ξ ↦ F ξ i) volume) :
    AEMeasurable (fun ξ ↦ ∑ i : ι, ENNReal.ofReal (‖F ξ i‖ ^ 2)) volume := by
  have hterm : ∀ i : ι, AEMeasurable (fun ξ : X ↦ ENNReal.ofReal (‖F ξ i‖ ^ 2)) volume :=
    fun i => ((hF i).norm.pow_const 2).ennreal_ofReal
  simpa using Finset.aemeasurable_fun_sum Finset.univ (fun i _ ↦ hterm i)

/-- The squared Euclidean density of the velocity spectrum is `AEMeasurable`. -/
lemma aemeasurable_vectorSpectrum_density (u : Vector) :
    AEMeasurable (fun ξ : X ↦ ∑ i : I3, ENNReal.ofReal (‖vectorSpectrum u ξ i‖ ^ 2))
      volume :=
  aemeasurable_norm_sq_ofReal_sum
    (fun i => (memLp_fourierCoord (fun x => u x i)).aemeasurable)

/-- The squared Euclidean density of the tensor spectrum, in nested `∑ i, ∑ j` form. -/
lemma aemeasurable_tensorSpectrum_density (τ : Tensor) :
    AEMeasurable (fun ξ : X ↦ ∑ i : I3, ∑ j : I3,
      ENNReal.ofReal (‖tensorSpectrum τ ξ i j‖ ^ 2)) volume := by
  have hrow : ∀ i : I3, AEMeasurable (fun ξ : X ↦ ∑ j : I3,
      ENNReal.ofReal (‖tensorSpectrum τ ξ i j‖ ^ 2)) volume :=
    fun i => aemeasurable_norm_sq_ofReal_sum
      (fun j => (memLp_fourierCoord (fun x => τ x i j)).aemeasurable)
  simpa using Finset.aemeasurable_fun_sum Finset.univ (fun i _ ↦ hrow i)

/-- Summing a curried finite family over the product index type equals nested sums. -/
lemma sum_prod_eq_sum_sum {ι κ γ : Type*} [Fintype ι] [Fintype κ] [AddCommMonoid γ]
    (g : ι → κ → γ) : (∑ p : ι × κ, g p.1 p.2) = ∑ i, ∑ j, g i j := by
  simpa using Fintype.sum_prod_type (fun p : ι × κ => g p.1 p.2)

/-- The tensor density is the same whether it is summed over `I3 × I3` or as `∑ i, ∑ j`. -/
lemma sum_prod_tensorSpectrum_density (τ : Tensor) (ξ : X) :
    (∑ p : I3 × I3, ENNReal.ofReal (‖tensorSpectrum τ ξ p.1 p.2‖ ^ 2)) =
      ∑ i : I3, ∑ j : I3, ENNReal.ofReal (‖tensorSpectrum τ ξ i j‖ ^ 2) :=
  sum_prod_eq_sum_sum (fun i j => ENNReal.ofReal (‖tensorSpectrum τ ξ i j‖ ^ 2))

/-- The squared Euclidean density of the tensor spectrum, in product-index form; this is
the index convention used by `OldroydB.tensorSobolevSq`. -/
lemma aemeasurable_tensorSpectrum_density_prod (τ : Tensor) :
    AEMeasurable (fun ξ : X ↦ ∑ p : I3 × I3,
      ENNReal.ofReal (‖tensorSpectrum τ ξ p.1 p.2‖ ^ 2)) volume :=
  aemeasurable_norm_sq_ofReal_sum
    (fun p => (memLp_fourierCoord (fun x => τ x p.1 p.2)).aemeasurable)

/-- The Leray multiplier of a componentwise `AEMeasurable` frequency family is again
`AEMeasurable`; the only non-polynomial ingredient is the measurable coefficient
`ξ i / ‖ξ‖ ^ 2`, which is handled by the division at `ξ = 0` convention. -/
lemma aemeasurable_leraySymbol_apply {v : X → I3 → ℂ}
    (hv : ∀ i, AEMeasurable (fun ξ ↦ v ξ i) volume) (i : I3) :
    AEMeasurable (fun ξ ↦ leraySymbol ξ (v ξ) i) volume := by
  have hcoord (j : I3) : Continuous (fun ξ : X ↦ ξ j) := (EuclideanSpace.proj j).continuous
  have hξ (j : I3) : AEMeasurable (fun ξ : X ↦ (ξ j : ℂ)) volume :=
    (Complex.ofRealCLM.continuous.comp (hcoord j)).aemeasurable
  have hcoeff : AEMeasurable (fun ξ : X ↦ ((ξ i / ‖ξ‖ ^ 2 : ℝ) : ℂ)) volume :=
    (Complex.ofRealCLM.continuous.measurable.comp
      ((hcoord i).measurable.div (continuous_norm.measurable.pow_const 2))).aemeasurable
  have hsum : AEMeasurable (fun ξ : X ↦ ∑ j : I3, (ξ j : ℂ) * v ξ j) volume :=
    Finset.aemeasurable_fun_sum Finset.univ (fun j _ ↦ (hξ j).mul (hv j))
  have h := (hv i).sub (hcoeff.mul hsum)
  convert h using 1
  ext ξ
  simp only [leraySymbol, Pi.sub_apply, Pi.mul_apply]

/-- The divergence symbol of the tensor spectrum is componentwise `AEMeasurable`. -/
lemma aemeasurable_divSymbol_apply (τ : Tensor) (i : I3) :
    AEMeasurable (fun ξ : X ↦ divSymbol ξ (tensorSpectrum τ ξ) i) volume := by
  have hcoord (j : I3) : Continuous (fun ξ : X ↦ ξ j) := (EuclideanSpace.proj j).continuous
  have hξ (j : I3) : AEMeasurable (fun ξ : X ↦ (ξ j : ℂ)) volume :=
    (Complex.ofRealCLM.continuous.comp (hcoord j)).aemeasurable
  have hA (j : I3) : AEMeasurable (fun ξ : X ↦ tensorSpectrum τ ξ i j) volume :=
    (memLp_fourierCoord (fun x => τ x i j)).aemeasurable
  have hsum : AEMeasurable (fun ξ : X ↦ ∑ j : I3, (ξ j : ℂ) * tensorSpectrum τ ξ i j)
      volume :=
    Finset.aemeasurable_fun_sum Finset.univ (fun j _ ↦ (hξ j).mul (hA j))
  have h := hsum.const_mul (2 * (Real.pi : ℂ) * Complex.I)
  convert h using 1
  ext ξ
  simp only [divSymbol]

/-- The squared Euclidean density of the projected-divergence spectrum is `AEMeasurable`.
This is the frequency density controlling the stress part of `E₁`. -/
lemma aemeasurable_pDivSpectrum_density (τ : Tensor) :
    AEMeasurable (fun ξ : X ↦ ∑ i : I3, ENNReal.ofReal (‖pDivSpectrum τ ξ i‖ ^ 2))
      volume := by
  have hdiv : ∀ i : I3, AEMeasurable (fun ξ : X ↦ divSymbol ξ (tensorSpectrum τ ξ) i) volume :=
    fun i => aemeasurable_divSymbol_apply τ i
  have hpdiv : ∀ i : I3, AEMeasurable (fun ξ : X ↦ pDivSpectrum τ ξ i) volume := by
    intro i
    simpa only [pDivSpectrum] using aemeasurable_leraySymbol_apply hdiv i
  exact aemeasurable_norm_sq_ofReal_sum hpdiv

end OldroydB
