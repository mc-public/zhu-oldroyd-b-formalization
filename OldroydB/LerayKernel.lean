module

public import OldroydB.LerayL2

/-! # The Leray kernel in frequency space

A spectrum with no transverse part (`ξ i * v j = ξ j * v i` for all `i j`) is parallel to
`ξ`, hence lies in the kernel of the Leray multiplier. The algebraic statement is then
lifted to an almost-everywhere statement about projected spectra; the only exceptional
frequency is the single point `ξ = 0`, which has measure zero. -/

public section

namespace OldroydB

open MeasureTheory
open scoped BigOperators

/-- A spectrum with no transverse part is annihilated by the Leray symbol.

If `ξ i * v j = ξ j * v i` for all `i j`, then `v` is parallel to `ξ`, and the projection
`v - ξ (ξ · v) / ‖ξ‖²` vanishes. Multiplying the cross identity by `ξ j` and summing over
`j` turns `ξ i * ∑ j, ξ j v j` into `(∑ j, ξ j²) * v i = ‖ξ‖² * v i`
(`EuclideanSpace.real_norm_sq_eq`); the coefficients are real, and `‖ξ‖² ≠ 0` lets the
common factor cancel. -/
theorem leraySymbol_eq_zero_of_cross (ξ : X) (v : I3 → ℂ) (hξ : ξ ≠ 0)
    (hcross : ∀ i j : I3, (ξ i : ℂ) * v j = (ξ j : ℂ) * v i) :
    leraySymbol ξ v = 0 := by
  have hc : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)
  have hsq_real : (∑ j : I3, (ξ j) ^ 2) = ‖ξ‖ ^ 2 := by
    simpa using (EuclideanSpace.real_norm_sq_eq ξ).symm
  have hsum_sq : (∑ j : I3, (ξ j : ℂ) * (ξ j : ℂ)) = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : (∑ j : I3, (ξ j : ℂ) * (ξ j : ℂ)) = ((∑ j : I3, (ξ j) ^ 2 : ℝ) : ℂ) := by
      push_cast
      simp only [pow_two]
    rw [h1, hsq_real]
  have hkey : ∀ i : I3, (ξ i : ℂ) * (∑ j : I3, (ξ j : ℂ) * v j)
      = ((‖ξ‖ ^ 2 : ℝ) : ℂ) * v i := by
    intro i
    calc (ξ i : ℂ) * (∑ j : I3, (ξ j : ℂ) * v j)
        = ∑ j : I3, (ξ i : ℂ) * ((ξ j : ℂ) * v j) := by rw [Finset.mul_sum]
      _ = ∑ j : I3, (ξ j : ℂ) * ((ξ j : ℂ) * v i) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [show (ξ i : ℂ) * ((ξ j : ℂ) * v j) = (ξ j : ℂ) * ((ξ i : ℂ) * v j) by ring]
          rw [hcross i j]
      _ = ∑ j : I3, ((ξ j : ℂ) * (ξ j : ℂ)) * v i := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          ring
      _ = (∑ j : I3, (ξ j : ℂ) * (ξ j : ℂ)) * v i := by rw [← Finset.sum_mul]
      _ = ((‖ξ‖ ^ 2 : ℝ) : ℂ) * v i := by rw [hsum_sq]
  have hci : ∀ i : I3, ((ξ i / ‖ξ‖ ^ 2 : ℝ) : ℂ)
      = (ξ i : ℂ) * (((‖ξ‖ ^ 2 : ℝ)⁻¹) : ℂ) := by
    intro i
    rw [div_eq_mul_inv]
    push_cast
    rfl
  have hk_mul : (((‖ξ‖ ^ 2 : ℝ)⁻¹) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) = 1 := by
    exact_mod_cast inv_mul_cancel₀ hc
  have hcS : ∀ i : I3,
      ((ξ i / ‖ξ‖ ^ 2 : ℝ) : ℂ) * (∑ j : I3, (ξ j : ℂ) * v j) = v i := by
    intro i
    rw [hci i]
    calc (ξ i : ℂ) * (((‖ξ‖ ^ 2 : ℝ)⁻¹) : ℂ) * (∑ j : I3, (ξ j : ℂ) * v j)
        = (((‖ξ‖ ^ 2 : ℝ)⁻¹) : ℂ) * ((ξ i : ℂ) * (∑ j : I3, (ξ j : ℂ) * v j)) := by ring
      _ = (((‖ξ‖ ^ 2 : ℝ)⁻¹) : ℂ) * (((‖ξ‖ ^ 2 : ℝ) : ℂ) * v i) := by rw [hkey i]
      _ = ((((‖ξ‖ ^ 2 : ℝ)⁻¹) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) * v i := by ring
      _ = 1 * v i := by rw [hk_mul]
      _ = v i := by ring
  funext i
  simp only [leraySymbol, Pi.zero_apply]
  rw [hcS i, sub_self]

/-- If the spectrum of `v` has no transverse part almost everywhere, then the projected
spectrum vanishes almost everywhere.

The only null set needed is the single point `ξ = 0`, where the Leray symbol is the
identity; that point has measure zero (`volume {0} = 0`). The algebraic statement
`leraySymbol_eq_zero_of_cross` then applies at every nonzero frequency. -/
theorem projectedSpectrum_eq_zero_of_cross {v : Vector}
    (h : ∀ᵐ ξ ∂(volume : Measure X), ∀ i j : I3,
      (ξ i : ℂ) * vectorSpectrum v ξ j = (ξ j : ℂ) * vectorSpectrum v ξ i) :
    ∀ᵐ ξ ∂(volume : Measure X), projectedSpectrum v ξ = 0 := by
  have hne : ∀ᵐ ξ ∂(volume : Measure X), ξ ≠ 0 := by
    rw [MeasureTheory.ae_iff]
    have hset : {x : X | ¬ x ≠ 0} = {0} := by
      ext x
      simp
    rw [hset]
    simp
  filter_upwards [h, hne] with ξ hcross hξ
  exact leraySymbol_eq_zero_of_cross ξ (vectorSpectrum v ξ) hξ hcross

end OldroydB
