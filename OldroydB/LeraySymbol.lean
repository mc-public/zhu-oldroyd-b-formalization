module

public import OldroydB.Energy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Algebra of the whole-space Leray multiplier in Zhu §3.1 -/

public section

namespace OldroydB

open scoped BigOperators

/-- The projected spectrum has zero component along `ξ`. At the zero frequency the factors
`ξ j` vanish, and no division by a nonzero length is required. -/
theorem sum_mul_leraySymbol (ξ : X) (v : I3 → ℂ) :
    (∑ j : I3, (ξ j : ℂ) * leraySymbol ξ v j) = 0 := by
  classical
  by_cases hξ : ξ = 0
  · subst hξ
    simp [leraySymbol]
  · have hc : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)
    have hreal : (∑ i : I3, ξ i * (ξ i / ‖ξ‖ ^ 2)) = 1 := by
      have h1 : ∀ i : I3, ξ i * (ξ i / ‖ξ‖ ^ 2) = (ξ i) ^ 2 / ‖ξ‖ ^ 2 := by
        intro i
        ring
      rw [Finset.sum_congr rfl (fun i _ ↦ h1 i), ← Finset.sum_div]
      have hsq : (∑ i : I3, (ξ i) ^ 2) = ‖ξ‖ ^ 2 :=
        by simpa using (EuclideanSpace.real_norm_sq_eq ξ).symm
      rw [hsq, div_self hc]
    have hcoef : (∑ i : I3, (ξ i : ℂ) * ((ξ i / ‖ξ‖ ^ 2 : ℝ) : ℂ)) = 1 := by
      have hcast : ((∑ i : I3, ξ i * (ξ i / ‖ξ‖ ^ 2) : ℝ) : ℂ) = 1 := by
        rw [hreal]
        norm_num
      rw [← hcast]
      push_cast
      rfl
    have hterm : ∀ j : I3, (ξ j : ℂ) * leraySymbol ξ v j =
        (ξ j : ℂ) * v j - (ξ j : ℂ) * ((ξ j / ‖ξ‖ ^ 2 : ℝ) : ℂ) *
          (∑ k : I3, (ξ k : ℂ) * v k) := by
      intro j
      simp only [leraySymbol]
      ring
    rw [Finset.sum_congr rfl (fun j _ ↦ hterm j), Finset.sum_sub_distrib, ← Finset.sum_mul, hcoef]
    ring

/-- Projection at a fixed frequency is idempotent, including the identity at zero. -/
theorem leraySymbol_idem (ξ : X) (v : I3 → ℂ) :
    leraySymbol ξ (leraySymbol ξ v) = leraySymbol ξ v := by
  funext i
  show leraySymbol ξ v i - ((ξ i / ‖ξ‖ ^ 2 : ℝ) : ℂ) *
    (∑ j : I3, (ξ j : ℂ) * leraySymbol ξ v j) = leraySymbol ξ v i
  rw [sum_mul_leraySymbol, mul_zero, sub_zero]

/-- The Leray multiplier is self-adjoint for the Euclidean pairing on complex components. -/
theorem leraySymbol_hermitian (ξ : X) (v w : I3 → ℂ) :
    (∑ i : I3, star (leraySymbol ξ v i) * w i) = ∑ i : I3, star (v i) * leraySymbol ξ w i := by
  set k : ℂ := (((‖ξ‖ ^ 2 : ℝ)⁻¹) : ℂ) with hk
  set sv : ℂ := ∑ j : I3, star (v j) * (ξ j : ℂ) with hsv
  set sw : ℂ := ∑ j : I3, (ξ j : ℂ) * w j with hsw
  have hci : ∀ i : I3, ((ξ i / ‖ξ‖ ^ 2 : ℝ) : ℂ) = (ξ i : ℂ) * k := by
    intro i
    rw [hk, div_eq_mul_inv]
    push_cast
    rfl
  have hstarc : ∀ i : I3, star ((ξ i / ‖ξ‖ ^ 2 : ℝ) : ℂ) = (ξ i : ℂ) * k := by
    intro i
    rw [← hci i]
    simp
  have hstarS : star (∑ j : I3, (ξ j : ℂ) * v j) = sv := by
    rw [hsv, star_sum]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [star_mul]
    simp
  have htermL : ∀ i : I3, star (leraySymbol ξ v i) * w i =
      star (v i) * w i - sv * (((ξ i : ℂ) * k) * w i) := by
    intro i
    rw [show leraySymbol ξ v i =
          v i - ((ξ i / ‖ξ‖ ^ 2 : ℝ) : ℂ) * (∑ j : I3, (ξ j : ℂ) * v j) by rfl,
      star_sub, star_mul, hstarS, hstarc i]
    ring
  have htermR : ∀ i : I3, star (v i) * leraySymbol ξ w i =
      star (v i) * w i - (star (v i) * ((ξ i : ℂ) * k)) * sw := by
    intro i
    rw [show leraySymbol ξ w i =
          w i - ((ξ i / ‖ξ‖ ^ 2 : ℝ) : ℂ) * (∑ j : I3, (ξ j : ℂ) * w j) by rfl,
      ← hsw, hci i]
    ring
  have hL : (∑ i : I3, star (leraySymbol ξ v i) * w i) =
      (∑ i : I3, star (v i) * w i) - sv * (sw * k) := by
    rw [Finset.sum_congr rfl (fun i _ ↦ htermL i), Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hstep : ∀ i ∈ (Finset.univ : Finset I3),
        ((ξ i : ℂ) * k) * w i = ((ξ i : ℂ) * w i) * k := by
      intro i _
      ring
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_mul, hsw]
  have hR : (∑ i : I3, star (v i) * leraySymbol ξ w i) =
      (∑ i : I3, star (v i) * w i) - (sv * k) * sw := by
    rw [Finset.sum_congr rfl (fun i _ ↦ htermR i), Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hstep : ∀ i ∈ (Finset.univ : Finset I3),
        star (v i) * ((ξ i : ℂ) * k) = (star (v i) * (ξ i : ℂ)) * k := by
      intro i _
      ring
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_mul, hsv]
  rw [hL, hR]
  ring

/-- The Leray symbol contracts the sum of squared component norms, not the Pi sup norm. -/
theorem leraySymbol_sum_norm_sq_le (ξ : X) (v : I3 → ℂ) :
    (∑ i : I3, ‖leraySymbol ξ v i‖ ^ 2) ≤ ∑ i : I3, ‖v i‖ ^ 2 := by
  have hpt (a b : ℂ) : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (a * star b).re := by
    rw [← Complex.normSq_eq_norm_sq (a + b), Complex.normSq_add,
      ← Complex.normSq_eq_norm_sq a, ← Complex.normSq_eq_norm_sq b]
    rfl
  have horth : (∑ i : I3, star (leraySymbol ξ v i) * (v i - leraySymbol ξ v i)) = 0 := by
    have h1 : (∑ i : I3, star (leraySymbol ξ v i) * v i) =
        ∑ i : I3, star (v i) * leraySymbol ξ v i := leraySymbol_hermitian ξ v v
    have h2 : (∑ i : I3, star (leraySymbol ξ v i) * leraySymbol ξ v i) =
        ∑ i : I3, star (v i) * leraySymbol ξ v i := by
      simpa only [leraySymbol_idem] using leraySymbol_hermitian ξ v (leraySymbol ξ v)
    simp_rw [mul_sub, Finset.sum_sub_distrib, h1, h2, sub_self]
  have horth' : (∑ i : I3, (leraySymbol ξ v i * star (v i - leraySymbol ξ v i)).re) = 0 := by
    rw [← Complex.re_sum]
    have hconj : (∑ i : I3, leraySymbol ξ v i * star (v i - leraySymbol ξ v i)) =
        star (∑ i : I3, star (leraySymbol ξ v i) * (v i - leraySymbol ξ v i)) := by
      rw [star_sum]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      rw [star_mul, star_star, mul_comm]
    rw [hconj, horth, star_zero]
    simp
  have hpoint : ∀ i : I3, ‖v i‖ ^ 2 =
      ‖leraySymbol ξ v i‖ ^ 2 + ‖v i - leraySymbol ξ v i‖ ^ 2 +
        2 * (leraySymbol ξ v i * star (v i - leraySymbol ξ v i)).re := by
    intro i
    calc
      ‖v i‖ ^ 2 = ‖leraySymbol ξ v i + (v i - leraySymbol ξ v i)‖ ^ 2 := by
        rw [add_comm (leraySymbol ξ v i), sub_add_cancel]
      _ = _ := hpt (leraySymbol ξ v i) (v i - leraySymbol ξ v i)
  have hsum : (∑ i : I3, ‖v i‖ ^ 2) =
      (∑ i : I3, ‖leraySymbol ξ v i‖ ^ 2) + ∑ i : I3, ‖v i - leraySymbol ξ v i‖ ^ 2 := by
    rw [Finset.sum_congr rfl (fun i _ ↦ hpoint i), Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h2 : (∑ i : I3, 2 * (leraySymbol ξ v i * star (v i - leraySymbol ξ v i)).re) = 0 := by
      rw [← Finset.mul_sum, horth', mul_zero]
    rw [h2, add_zero]
  have hnonneg : (0 : ℝ) ≤ ∑ i : I3, ‖v i - leraySymbol ξ v i‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ ↦ by positivity)
  linarith only [hsum, hnonneg]

/-- Leray projection of a sum at a fixed frequency. -/
theorem leraySymbol_add (ξ : X) (v w : I3 → ℂ) :
    leraySymbol ξ (v + w) = leraySymbol ξ v + leraySymbol ξ w := by
  funext i
  simp only [leraySymbol, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

/-- Leray projection of a difference at a fixed frequency. -/
theorem leraySymbol_sub (ξ : X) (v w : I3 → ℂ) :
    leraySymbol ξ (v - w) = leraySymbol ξ v - leraySymbol ξ w := by
  funext i
  simp only [leraySymbol, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

/-- The complementary spectrum is longitudinal: its cross components with `ξ` vanish. -/
theorem leraySymbol_complement_cross (ξ : X) (v : I3 → ℂ) (i j : I3) :
    (ξ i : ℂ) * (v j - leraySymbol ξ v j) = (ξ j : ℂ) * (v i - leraySymbol ξ v i) := by
  set k : ℂ := (((‖ξ‖ ^ 2 : ℝ)⁻¹) : ℂ) with hk
  have hci (m : I3) : ((ξ m / ‖ξ‖ ^ 2 : ℝ) : ℂ) = (ξ m : ℂ) * k := by
    rw [hk, div_eq_mul_inv]
    push_cast
    rfl
  simp only [leraySymbol]
  rw [hci i, hci j]
  ring

end OldroydB
