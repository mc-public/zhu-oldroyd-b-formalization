module

public import OldroydB.Energy

/-!
# Pointwise interpolation inequalities for the Zhu energy weights

For `r = absDSymbol ξ = 2 * Real.pi * ‖ξ‖` and `x = r ^ 2`, the energy weights of
`OldroydB.Energy` satisfy the four pointwise inequalities that form the algebraic core
of the frequency-level interpolation `E₁ ≲ E₀ ^ (1/2) * E₂ ^ (1/2)` written
immediately after (3.2) in Zhu (JFA 2018). These are statements about the explicit
weights only: no PDE, no Leray projection, and no measurability hypothesis is used.

Writing `W(k, d) = sobolevWeight k d ξ = ofReal (r ^ (2 * d) * ∑_{j=0}^k r ^ (2*j))`,
all four inequalities reduce to the real polynomial inequalities
`(1 + x) ^ 2 ≤ 2 * (1 + x + x ^ 2)` and
`(1 + x + x ^ 2) ^ 2 ≤ 2 * (1 + x + x ^ 2 + x ^ 3) * (1 + x)` at `x = r ^ 2 ≥ 0`.
The hypothesis `ξ ≠ 0` is exactly `r > 0`, so that an inverse power of `r` cancels a
positive one. The fourth inequality is the stress-supremum weight for which
`|ŵ| ^ 2 ≤ r ^ 2 * |τ̂| ^ 2` is consumed downstream; that spectral estimate is not
proved in this module.
-/

@[expose] public noncomputable section

namespace OldroydB

open MeasureTheory
open scoped BigOperators ENNReal

/-- The finite real sum `∑_{j=0}^{k} r ^ (2 * j)` occurring in `sobolevWeight`. -/
def weightSum (k : ℕ) (r : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), r ^ (2 * j)

/-- The real-valued weight whose `ENNReal.ofReal` is `sobolevWeight`. -/
def realSobolevWeight (k : ℕ) (d : ℤ) (r : ℝ) : ℝ :=
  (r ^ d) ^ 2 * weightSum k r

/-- `weightSum` is a sum of even powers, hence nonnegative, for every sign of `r`. -/
lemma weightSum_nonneg (k : ℕ) (r : ℝ) : 0 ≤ weightSum k r := by
  unfold weightSum
  refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [show r ^ (2 * j) = (r ^ 2) ^ j by rw [pow_mul]]
  positivity

/-- The argument of the `ENNReal.ofReal` in `sobolevWeight` is nonnegative. -/
lemma realSobolevWeight_nonneg (k : ℕ) (d : ℤ) (r : ℝ) : 0 ≤ realSobolevWeight k d r :=
  mul_nonneg (sq_nonneg _) (weightSum_nonneg k r)

/-- The empty geometric sum. -/
lemma weightSum_zero (r : ℝ) : weightSum 0 r = 1 := by simp [weightSum]

/-- The linear geometric sum, i.e. the squared `H¹` weight without the homogeneous order. -/
lemma weightSum_one (r : ℝ) : weightSum 1 r = 1 + r ^ 2 := by
  simp [weightSum, Finset.sum_range_succ]

/-- The quadratic geometric sum. -/
lemma weightSum_two (r : ℝ) : weightSum 2 r = 1 + r ^ 2 + r ^ 4 := by
  simp [weightSum, Finset.sum_range_succ]

/-- The cubic geometric sum. -/
lemma weightSum_three (r : ℝ) : weightSum 3 r = 1 + r ^ 2 + r ^ 4 + r ^ 6 := by
  simp [weightSum, Finset.sum_range_succ]

/-- `(1+x)² ≤ 2(1+x+x²)` for every real `x`; the `x = r ^ 2` case is the low-order
weight inequality, with no sign hypothesis needed. -/
lemma one_add_sq_le_two_mul_one_add_add_sq (x : ℝ) :
    (1 + x) ^ 2 ≤ 2 * (1 + x + x ^ 2) := by
  nlinarith [sq_nonneg x]

/-- `(1+x+x²)² ≤ 2(1+x+x²+x³)(1+x)` for `x ≥ 0`; this is the cubic interpolation core
behind the `W₂` versus `W₃` inequalities. -/
lemma add_one_add_sq_sq_le_two_mul (x : ℝ) (hx : 0 ≤ x) :
    (1 + x + x ^ 2) ^ 2 ≤ 2 * (1 + x + x ^ 2 + x ^ 3) * (1 + x) := by
  nlinarith [sq_nonneg (x ^ 2 + x), hx, sq_nonneg x]

/-- `S₁² ≤ 2 S₂` with `Sₖ = weightSum k r`, the real form of the `W(1,0)` inequality. -/
lemma weightSum_one_sq_le (r : ℝ) : weightSum 1 r ^ 2 ≤ 2 * weightSum 2 r := by
  rw [weightSum_one, weightSum_two]
  have hsq : (r ^ 2) ^ 2 = r ^ 4 := by ring
  rw [← hsq]
  exact one_add_sq_le_two_mul_one_add_add_sq (r ^ 2)

/-- `S₂² ≤ 2 S₃ S₁` with `Sₖ = weightSum k r`, the real form of the `W(2,·)`
inequalities. -/
lemma weightSum_two_sq_le (r : ℝ) :
    weightSum 2 r ^ 2 ≤ 2 * weightSum 3 r * weightSum 1 r := by
  rw [weightSum_one, weightSum_two, weightSum_three]
  have hsq : (r ^ 2) ^ 2 = r ^ 4 := by ring
  have hcu : (r ^ 2) ^ 3 = r ^ 6 := by ring
  rw [← hsq, ← hcu]
  exact add_one_add_sq_sq_le_two_mul (r ^ 2) (sq_nonneg r)

/-- The real symbol `2π‖ξ‖` is positive away from the null frequency. -/
lemma absDSymbol_pos {ξ : X} (hξ : ξ ≠ 0) : 0 < absDSymbol ξ := by
  unfold absDSymbol
  have h : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  positivity

/-- `sobolevWeight` is the `ENNReal.ofReal` of the real weight `realSobolevWeight`. -/
lemma sobolevWeight_eq_ofReal (k : ℕ) (d : ℤ) (ξ : X) :
    sobolevWeight k d ξ = ENNReal.ofReal (realSobolevWeight k d (absDSymbol ξ)) := rfl

/-- Transfer of `(ofReal a)² ≤ 2 * ofReal b * ofReal c` from the real inequality. -/
lemma ofReal_sq_le_two_mul_ofReal_mul {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : a ^ 2 ≤ 2 * b * c) :
    ENNReal.ofReal a ^ 2 ≤ (2 : ℝ≥0∞) * ENNReal.ofReal b * ENNReal.ofReal c := by
  rw [← ENNReal.ofReal_pow ha]
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← ENNReal.ofReal_mul' hc]
  exact ENNReal.ofReal_le_ofReal h

/-- Transfer of `ofReal q * (ofReal b)² ≤ 2 * ofReal c * ofReal d` from the reals. -/
lemma ofReal_mul_sq_le_two_mul_ofReal_mul {q b c d : ℝ} (hq : 0 ≤ q) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (h : q * b ^ 2 ≤ 2 * c * d) :
    ENNReal.ofReal q * ENNReal.ofReal b ^ 2 ≤
      (2 : ℝ≥0∞) * ENNReal.ofReal c * ENNReal.ofReal d := by
  rw [← ENNReal.ofReal_pow hb]
  rw [← ENNReal.ofReal_mul hq]
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← ENNReal.ofReal_mul' hd]
  exact ENNReal.ofReal_le_ofReal h

/-- Real form of `(W(2,0))² ≤ 2 * W(3,-1) * W(1,1)` away from `r = 0`. -/
lemma realSobolevWeight_two_zero_sq_le (r : ℝ) (hr : 0 < r) :
    realSobolevWeight 2 0 r ^ 2 ≤
      2 * realSobolevWeight 3 (-1) r * realSobolevWeight 1 1 r := by
  unfold realSobolevWeight
  have h0 : (r ^ (0 : ℤ)) ^ 2 = 1 := by simp
  have hm1 : (r ^ (-1 : ℤ)) ^ 2 = (r ^ 2)⁻¹ := by field_simp
  have h1 : (r ^ (1 : ℤ)) ^ 2 = r ^ 2 := by simp
  rw [h0, hm1, h1]
  have h := weightSum_two_sq_le r
  field_simp
  nlinarith [h, sq_nonneg r]

/-- Real form of `(W(2,1))² ≤ 2 * W(3,0) * W(1,2)` away from `r = 0`. -/
lemma realSobolevWeight_two_one_sq_le (r : ℝ) (hr : 0 < r) :
    realSobolevWeight 2 1 r ^ 2 ≤
      2 * realSobolevWeight 3 0 r * realSobolevWeight 1 2 r := by
  unfold realSobolevWeight
  have h0 : (r ^ (0 : ℤ)) ^ 2 = 1 := by simp
  have h1 : (r ^ (1 : ℤ)) ^ 2 = r ^ 2 := by simp
  have h2 : (r ^ (2 : ℤ)) ^ 2 = r ^ 4 := by rw [zpow_two]; ring
  rw [h0, h1, h2]
  have h := weightSum_two_sq_le r
  have hr4 : (0 : ℝ) ≤ r ^ 4 := by positivity
  calc
    (r ^ 2 * weightSum 2 r) ^ 2 = r ^ 4 * weightSum 2 r ^ 2 := by ring
    _ ≤ r ^ 4 * (2 * weightSum 3 r * weightSum 1 r) :=
      mul_le_mul_of_nonneg_left h hr4
    _ = 2 * (1 * weightSum 3 r) * (r ^ 4 * weightSum 1 r) := by ring

/-- Real form of `(W(1,0))² ≤ 2 * W(2,-1) * W(0,1)` away from `r = 0`. -/
lemma realSobolevWeight_one_zero_sq_le (r : ℝ) (hr : 0 < r) :
    realSobolevWeight 1 0 r ^ 2 ≤
      2 * realSobolevWeight 2 (-1) r * realSobolevWeight 0 1 r := by
  unfold realSobolevWeight
  have h0 : (r ^ (0 : ℤ)) ^ 2 = 1 := by simp
  have hm1 : (r ^ (-1 : ℤ)) ^ 2 = (r ^ 2)⁻¹ := by field_simp
  have h1 : (r ^ (1 : ℤ)) ^ 2 = r ^ 2 := by simp
  rw [h0, hm1, h1, weightSum_zero]
  have h := weightSum_one_sq_le r
  field_simp
  nlinarith [h, sq_nonneg r]

/-- Real form of `r² * (W(2,-1))² ≤ 2 * W(3,-1) * W(1,0)` away from `r = 0`: the
stress-supremum weight with the extra factor `r² = |DSymbol|²`. -/
lemma realSobolevWeight_two_neg_one_sq_le (r : ℝ) (hr : 0 < r) :
    r ^ 2 * realSobolevWeight 2 (-1) r ^ 2 ≤
      2 * realSobolevWeight 3 (-1) r * realSobolevWeight 1 0 r := by
  unfold realSobolevWeight
  have h0 : (r ^ (0 : ℤ)) ^ 2 = 1 := by simp
  have hm1 : (r ^ (-1 : ℤ)) ^ 2 = (r ^ 2)⁻¹ := by field_simp
  rw [hm1, h0]
  have h := weightSum_two_sq_le r
  field_simp
  nlinarith [h, sq_nonneg r]

/-- `(W(2,0))² ≤ 2 * W(3,-1) * W(1,1)` for `ξ ≠ 0`; one of the four pointwise
interpolation weights after (3.2) of Zhu (JFA 2018). -/
theorem sobolevWeight_two_zero_sq_le (ξ : X) (hξ : ξ ≠ 0) :
    sobolevWeight 2 0 ξ ^ 2 ≤ 2 * sobolevWeight 3 (-1) ξ * sobolevWeight 1 1 ξ := by
  have hr : 0 < absDSymbol ξ := absDSymbol_pos hξ
  rw [sobolevWeight_eq_ofReal]
  exact ofReal_sq_le_two_mul_ofReal_mul (realSobolevWeight_nonneg 2 0 _)
    (realSobolevWeight_nonneg 1 1 _) (realSobolevWeight_two_zero_sq_le _ hr)

/-- `(W(2,1))² ≤ 2 * W(3,0) * W(1,2)` for `ξ ≠ 0`; one of the four pointwise
interpolation weights after (3.2) of Zhu (JFA 2018). -/
theorem sobolevWeight_two_one_sq_le (ξ : X) (hξ : ξ ≠ 0) :
    sobolevWeight 2 1 ξ ^ 2 ≤ 2 * sobolevWeight 3 0 ξ * sobolevWeight 1 2 ξ := by
  have hr : 0 < absDSymbol ξ := absDSymbol_pos hξ
  rw [sobolevWeight_eq_ofReal]
  exact ofReal_sq_le_two_mul_ofReal_mul (realSobolevWeight_nonneg 2 1 _)
    (realSobolevWeight_nonneg 1 2 _) (realSobolevWeight_two_one_sq_le _ hr)

/-- `(W(1,0))² ≤ 2 * W(2,-1) * W(0,1)` for `ξ ≠ 0`; the low-order pointwise
interpolation weight after (3.2) of Zhu (JFA 2018). -/
theorem sobolevWeight_one_zero_sq_le (ξ : X) (hξ : ξ ≠ 0) :
    sobolevWeight 1 0 ξ ^ 2 ≤ 2 * sobolevWeight 2 (-1) ξ * sobolevWeight 0 1 ξ := by
  have hr : 0 < absDSymbol ξ := absDSymbol_pos hξ
  rw [sobolevWeight_eq_ofReal]
  exact ofReal_sq_le_two_mul_ofReal_mul (realSobolevWeight_nonneg 1 0 _)
    (realSobolevWeight_nonneg 0 1 _) (realSobolevWeight_one_zero_sq_le _ hr)

/-- `|DSymbol ξ|² * (W(2,-1))² ≤ 2 * W(3,-1) * W(1,0)` for `ξ ≠ 0`; this is the
weighted stress-supremum inequality, whose proof here does not use the downstream
spectral estimate `|ŵ| ^ 2 ≤ r ^ 2 * |τ̂| ^ 2`. -/
theorem absDSymbol_sq_mul_sobolevWeight_two_neg_one_sq_le (ξ : X) (hξ : ξ ≠ 0) :
    ENNReal.ofReal (absDSymbol ξ ^ 2) * sobolevWeight 2 (-1) ξ ^ 2 ≤
      2 * sobolevWeight 3 (-1) ξ * sobolevWeight 1 0 ξ := by
  have hr : 0 < absDSymbol ξ := absDSymbol_pos hξ
  rw [sobolevWeight_eq_ofReal]
  exact ofReal_mul_sq_le_two_mul_ofReal_mul (sq_nonneg _)
    (realSobolevWeight_nonneg 2 (-1) _) (realSobolevWeight_nonneg 1 0 _)
    (realSobolevWeight_two_neg_one_sq_le _ hr)

end OldroydB
