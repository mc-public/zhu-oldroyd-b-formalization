module

public import OldroydB.Commutator
public import OldroydB.LeraySymbol
public import OldroydB.SpectralDerivative
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Leray projection on `L²` spectra and uniqueness of its physical representatives -/

public section

namespace OldroydB

open MeasureTheory
open scoped BigOperators LineDeriv

/-- Each component of a projected spectrum belongs to `L²`. Its representative is bounded
by the sum of the magnitudes of the input components. -/
theorem memLp_projectedSpectrum (u : Vector) (i : I3) :
    MemLp (fun ξ ↦ projectedSpectrum u ξ i) 2 (volume : Measure X) := by
  have hcoord (j : I3) : Continuous (fun ξ : X ↦ ξ j) :=
    (EuclideanSpace.proj j).continuous
  have hξ (j : I3) : AEStronglyMeasurable (fun ξ : X ↦ (ξ j : ℂ)) volume :=
    (Complex.ofRealCLM.continuous.comp (hcoord j)).aestronglyMeasurable
  have hhat (j : I3) : MemLp (fun ξ ↦ vectorSpectrum u ξ j) 2 (volume : Measure X) :=
    memLp_fourierCoord (fun x ↦ u x j)
  have hcoeff : AEStronglyMeasurable (fun ξ : X ↦ ((ξ i / ‖ξ‖ ^ 2 : ℝ) : ℂ)) volume :=
    (Complex.ofRealCLM.continuous.measurable.comp
      ((hcoord i).measurable.div (continuous_norm.measurable.pow_const 2))).aestronglyMeasurable
  have hsum : AEStronglyMeasurable (fun ξ : X ↦ ∑ j : I3, (ξ j : ℂ) * vectorSpectrum u ξ j)
      volume := Finset.aestronglyMeasurable_fun_sum Finset.univ
    (fun j _ ↦ (hξ j).mul (hhat j).aestronglyMeasurable)
  have hmeas : AEStronglyMeasurable (fun ξ ↦ projectedSpectrum u ξ i) volume :=
    (hhat i).aestronglyMeasurable.sub (hcoeff.mul hsum)
  have hL2 : MemLp (fun ξ : X ↦ ∑ j : I3, ‖vectorSpectrum u ξ j‖) 2 volume :=
    memLp_finsetSum Finset.univ (fun j _ ↦ (hhat j).norm)
  refine hL2.mono' hmeas (Filter.Eventually.of_forall fun ξ ↦ ?_)
  apply le_of_sq_le_sq _ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  calc
    ‖projectedSpectrum u ξ i‖ ^ 2 ≤ ∑ j : I3, ‖projectedSpectrum u ξ j‖ ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖projectedSpectrum u ξ j‖) (Finset.mem_univ i)
    _ ≤ ∑ j : I3, ‖vectorSpectrum u ξ j‖ ^ 2 :=
      leraySymbol_sum_norm_sq_le ξ (vectorSpectrum u ξ)
    _ ≤ (∑ j : I3, ‖vectorSpectrum u ξ j‖) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)

/-- Projecting a sum of two `L²` fields adds the two projected spectra. -/
theorem projectedSpectrum_add {u v : Vector} (hu : VelocityL2 u) (hv : VelocityL2 v) :
    ∀ᵐ ξ ∂(volume : Measure X),
      projectedSpectrum (u + v) ξ = projectedSpectrum u ξ + projectedSpectrum v ξ := by
  filter_upwards [vectorSpectrum_add hu hv] with ξ hξ
  simp only [projectedSpectrum, hξ, leraySymbol_add]

/-- Projecting a difference of two `L²` fields subtracts the two projected spectra. -/
theorem projectedSpectrum_sub {u v : Vector} (hu : VelocityL2 u) (hv : VelocityL2 v) :
    ∀ᵐ ξ ∂(volume : Measure X),
      projectedSpectrum (u - v) ξ = projectedSpectrum u ξ - projectedSpectrum v ξ := by
  filter_upwards [vectorSpectrum_sub hu hv] with ξ hξ
  simp only [projectedSpectrum, hξ, leraySymbol_sub]

/-- Any two real spatial representatives of the Leray projection agree almost everywhere. -/
theorem IsLerayProjection.ae_eq {u v w : Vector} (hv : IsLerayProjection u v)
    (hw : IsLerayProjection u w) : v =ᵐ[(volume : Measure X)] w := by
  apply ae_eq_of_vectorSpectrum_eq hv.2.1 hw.2.1
  filter_upwards [hv.2.2, hw.2.2] with ξ hξ hξ'
  exact hξ.trans hξ'.symm

/-- A representative of a projected field is unchanged by projecting it again. -/
theorem IsLerayProjection.idem {u w : Vector} (h : IsLerayProjection u w) :
    IsLerayProjection w w := by
  refine ⟨h.2.1, h.2.1, ?_⟩
  filter_upwards [h.2.2] with ξ hξ
  simp only [projectedSpectrum] at hξ ⊢
  rw [hξ, leraySymbol_idem]

/-- The complementary field has longitudinal spectrum, with one null set for all pairs
of coordinate indices. -/
theorem IsLerayProjection.complement_cross {u w : Vector} (h : IsLerayProjection u w) :
    ∀ᵐ ξ ∂(volume : Measure X), ∀ i j : I3,
      (ξ i : ℂ) * vectorSpectrum (u - w) ξ j = (ξ j : ℂ) * vectorSpectrum (u - w) ξ i := by
  filter_upwards [vectorSpectrum_sub h.1 h.2.1, h.2.2] with ξ hsub hξ
  intro i j
  rw [hsub, hξ]
  exact leraySymbol_complement_cross ξ (vectorSpectrum u ξ) i j

/-- The complementary field is curl-free in tempered distributions; no classical derivative
of the complementary field is required to be in `L²`. -/
theorem IsLerayProjection.complement_partials {u w : Vector} (h : IsLerayProjection u w)
    (i j : I3) :
    ∂_{e i} (scalarDistribution (fun x ↦ (u - w) x j) (velocityL2_sub h.1 h.2.1 j)) =
      ∂_{e j} (scalarDistribution (fun x ↦ (u - w) x i) (velocityL2_sub h.1 h.2.1 i)) :=
  scalarDistribution_partials_eq_of_fourier i j (velocityL2_sub h.1 h.2.1 j)
    (velocityL2_sub h.1 h.2.1 i) (h.complement_cross.mono (fun _ hξ ↦ hξ i j))

/-- A continuously differentiable complementary representative is curl-free pointwise. -/
theorem IsLerayProjection.complement_dx_eq {u w : Vector} (h : IsLerayProjection u w)
    (hc : ∀ k : I3, ContDiff ℝ 1 (fun x ↦ (u - w) x k)) (i j : I3) :
    dx i (fun x ↦ (u - w) x j) = dx j (fun x ↦ (u - w) x i) :=
  eq_dx_of_scalarDistribution_partials_eq i j (velocityL2_sub h.1 h.2.1 j)
    (velocityL2_sub h.1 h.2.1 i) (hc j) (hc i) (h.complement_partials i j)

end OldroydB
