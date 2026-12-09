module

public import OldroydB.LeraySymbol

/-!
# Frequencywise contraction of the projected-divergence spectrum

This module proves the pointwise frequency bound
`∑ i, ‖pDivSpectrum τ ξ i‖ ^ 2 ≤ absDSymbol ξ ^ 2 * ∑ i, ∑ j, ‖tensorSpectrum τ ξ i j‖ ^ 2`
which is the stress-level frequency interface needed before the `E₁` interpolation
estimates of Zhu (JFA 2018), §3. It combines the already audited Euclidean contraction
`OldroydB.leraySymbol_sum_norm_sq_le` with a Cauchy–Schwarz bound for the divergence
symbol on each row. No hypothesis `ξ ≠ 0` is needed: at the null frequency the symbol
`absDSymbol 0` vanishes and so do the divergence rows, and the Leray symbol is the
identity there by the `zpow`/inverse convention of `OldroydB.Energy`.

The bound is purely spectral and componentwise. It does not prove the energy
interpolation chain, does not require the tensor spectrum to have finite Sobolev norm,
and introduces no new hypotheses or axioms.
-/

public section

namespace OldroydB

open scoped BigOperators

/-- Finite Cauchy–Schwarz for the divergence row: the `ξ`-weighted row sum is controlled
by `‖ξ‖` times the row Euclidean norm of the tensor spectrum. -/
lemma divSymbol_row_norm_sq (ξ : X) (a : I3 → ℂ) :
    ‖∑ j : I3, (ξ j : ℂ) * a j‖ ^ 2 ≤ ‖ξ‖ ^ 2 * ∑ j : I3, ‖a j‖ ^ 2 := by
  have hn : ‖∑ j : I3, (ξ j : ℂ) * a j‖ ≤ ∑ j : I3, |ξ j| * ‖a j‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl
    intro j _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hsquare : ‖∑ j : I3, (ξ j : ℂ) * a j‖ ^ 2 ≤ (∑ j : I3, |ξ j| * ‖a j‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hcs : (∑ j : I3, |ξ j| * ‖a j‖) ^ 2 ≤
      (∑ j : I3, |ξ j| ^ 2) * ∑ j : I3, ‖a j‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hnorm : (∑ j : I3, |ξ j| ^ 2) = ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro j _
    rw [sq_abs]
  calc
    ‖∑ j : I3, (ξ j : ℂ) * a j‖ ^ 2 ≤ (∑ j : I3, |ξ j| * ‖a j‖) ^ 2 := hsquare
    _ ≤ (∑ j : I3, |ξ j| ^ 2) * ∑ j : I3, ‖a j‖ ^ 2 := hcs
    _ = ‖ξ‖ ^ 2 * ∑ j : I3, ‖a j‖ ^ 2 := by rw [hnorm]

/-- The divergence symbol contracts a matrix spectrum into the `‖ξ‖`-scaled sum of
squared entry norms. This is the row-by-row reduction behind the projected bound. -/
lemma divSymbol_sum_norm_sq_le (ξ : X) (A : Matrix I3 I3 ℂ) :
    (∑ i : I3, ‖divSymbol ξ A i‖ ^ 2) ≤
      absDSymbol ξ ^ 2 * ∑ i : I3, ∑ j : I3, ‖A i j‖ ^ 2 := by
  have hrow : ∀ i : I3, ‖divSymbol ξ A i‖ ^ 2 =
      (2 * Real.pi) ^ 2 * ‖∑ j : I3, (ξ j : ℂ) * A i j‖ ^ 2 := by
    intro i
    have hnorm : ‖divSymbol ξ A i‖ = 2 * Real.pi * ‖∑ j : I3, (ξ j : ℂ) * A i j‖ := by
      simp only [divSymbol]
      rw [norm_mul]
      congr 1
      rw [norm_mul, norm_mul]
      simp
    rw [hnorm]
    ring
  have hinner : ∀ i : I3, ‖∑ j : I3, (ξ j : ℂ) * A i j‖ ^ 2 ≤
      ‖ξ‖ ^ 2 * ∑ j : I3, ‖A i j‖ ^ 2 :=
    fun i => divSymbol_row_norm_sq ξ (fun j => A i j)
  calc
    (∑ i : I3, ‖divSymbol ξ A i‖ ^ 2) =
        ∑ i : I3, (2 * Real.pi) ^ 2 * ‖∑ j : I3, (ξ j : ℂ) * A i j‖ ^ 2 :=
      Finset.sum_congr rfl (fun i _ => hrow i)
    _ = (2 * Real.pi) ^ 2 * ∑ i : I3, ‖∑ j : I3, (ξ j : ℂ) * A i j‖ ^ 2 := by
      rw [Finset.mul_sum]
    _ ≤ (2 * Real.pi) ^ 2 * ∑ i : I3, ‖ξ‖ ^ 2 * ∑ j : I3, ‖A i j‖ ^ 2 := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hinner i)) (by positivity)
    _ = ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) * ∑ i : I3, ∑ j : I3, ‖A i j‖ ^ 2 := by
      rw [← Finset.mul_sum]
      ring
    _ = absDSymbol ξ ^ 2 * ∑ i : I3, ∑ j : I3, ‖A i j‖ ^ 2 := by
      rw [absDSymbol]
      ring

/-- Frequencywise contraction of the projected-divergence spectrum: the Leray projection
cannot increase the squared component sum of `divSymbol`, and the divergence symbol costs
exactly `absDSymbol ξ ^ 2` on the squared tensor spectrum. Valid at every frequency,
including `ξ = 0`; this is the stress-level interface for the `E₁` estimates. -/
theorem pDivSpectrum_sum_norm_sq_le (τ : Tensor) (ξ : X) :
    (∑ i : I3, ‖pDivSpectrum τ ξ i‖ ^ 2) ≤
      absDSymbol ξ ^ 2 * ∑ i : I3, ∑ j : I3, ‖tensorSpectrum τ ξ i j‖ ^ 2 :=
  (leraySymbol_sum_norm_sq_le ξ (divSymbol ξ (tensorSpectrum τ ξ))).trans
    (divSymbol_sum_norm_sq_le ξ (tensorSpectrum τ ξ))

end OldroydB
