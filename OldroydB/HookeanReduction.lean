module

public import OldroydB.Model
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-! # The Hookean change of variables in Zhu (2.1)–(2.2) -/

public section

namespace OldroydB

/-- For `G = FFᵀ - I`, the Hookean stretching terms move to the left of the stress
equation as the objective term with `b = -1`. Here `A` is the velocity gradient. -/
theorem qMat_neg_one (G A : M) : qMat (-1) G A = -(A * G + G * A.transpose) := by
  ext i j
  simp only [qMat, symPart, skewPart, Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.transpose_apply, Matrix.smul_apply, Matrix.neg_apply, Fin.sum_univ_three]
  ring

open scoped BigOperators

/-- Within an interval, the time derivative of `FFᵀ - I` is `dF Fᵀ + F dFᵀ`. -/
theorem dtOn_hookeanPerturbation {J : Set ℝ} {F : ℝ → Tensor} {t : ℝ} {x : X}
    (hJ : UniqueDiffWithinAt ℝ J t)
    (hF : ∀ a k : I3, DifferentiableWithinAt ℝ (fun s ↦ F s x a k) J t) (i j : I3) :
    let dF : M := Matrix.of fun a k ↦ dtOn J (fun s y ↦ F s y a k) t x
    dtOn J (fun s y ↦ hookeanPerturbation (F s) y i j) t x =
      (dF * (F t x).transpose + F t x * dF.transpose) i j := by
  have hterm : ∀ k : I3, HasDerivWithinAt (fun s ↦ F s x i k * F s x j k)
      (derivWithin (fun s ↦ F s x i k) J t * F t x j k +
        F t x i k * derivWithin (fun s ↦ F s x j k) J t) J t :=
    fun k ↦ (hF i k).hasDerivWithinAt.mul (hF j k).hasDerivWithinAt
  have hsum : HasDerivWithinAt (fun s ↦ ∑ k : I3, F s x i k * F s x j k)
      (∑ k : I3, (derivWithin (fun s ↦ F s x i k) J t * F t x j k +
        F t x i k * derivWithin (fun s ↦ F s x j k) J t)) J t :=
    HasDerivWithinAt.fun_sum (u := Finset.univ) fun k _ ↦ hterm k
  let dF : M := Matrix.of fun a k ↦ derivWithin (fun s ↦ F s x a k) J t
  have hgram : HasDerivWithinAt (fun s ↦ (F s x * (F s x).transpose) i j)
      ((dF * (F t x).transpose + F t x * dF.transpose) i j) J t := by
    simpa only [dF, Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply,
      Matrix.of_apply, Finset.sum_add_distrib] using hsum
  have hdiff : HasDerivWithinAt (fun s ↦ hookeanPerturbation (F s) x i j)
      ((dF * (F t x).transpose + F t x * dF.transpose) i j) J t := by
    simpa only [hookeanPerturbation, hookeanStress, hookeanGram, Matrix.sub_apply]
      using hgram.sub_const ((1 : M) i j)
  exact hdiff.derivWithin hJ

/-- In each spatial coordinate, the derivative of `FFᵀ - I` obeys the Gram product rule. -/
theorem dx_hookeanPerturbation {F : Tensor} {x : X}
    (hF : ∀ a k : I3, DifferentiableAt ℝ (fun y ↦ F y a k) x) (d i j : I3) :
    let dF : M := Matrix.of fun a k ↦ dx d (fun y ↦ F y a k) x
    dx d (fun y ↦ hookeanPerturbation F y i j) x =
      (dF * (F x).transpose + F x * dF.transpose) i j := by
  have hterm : ∀ k : I3, HasFDerivAt (fun y ↦ F y i k * F y j k)
      (F x i k • fderiv ℝ (fun y ↦ F y j k) x + F x j k • fderiv ℝ (fun y ↦ F y i k) x) x :=
    fun k ↦ (hF i k).hasFDerivAt.mul (hF j k).hasFDerivAt
  have hsum : HasFDerivAt (fun y ↦ ∑ k : I3, F y i k * F y j k)
      (∑ k : I3, (F x i k • fderiv ℝ (fun y ↦ F y j k) x +
        F x j k • fderiv ℝ (fun y ↦ F y i k) x)) x :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hterm k
  have hgram : HasFDerivAt (fun y ↦ (F y * (F y).transpose) i j)
      (∑ k : I3, (F x i k • fderiv ℝ (fun y ↦ F y j k) x +
        F x j k • fderiv ℝ (fun y ↦ F y i k) x)) x := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply] using hsum
  have hdiff : HasFDerivAt (fun y ↦ hookeanPerturbation F y i j)
      (∑ k : I3, (F x i k • fderiv ℝ (fun y ↦ F y j k) x +
        F x j k • fderiv ℝ (fun y ↦ F y i k) x)) x := by
    simpa only [hookeanPerturbation, hookeanStress, hookeanGram, Matrix.sub_apply]
      using hgram.sub_const ((1 : M) i j)
  change fderiv ℝ (fun y ↦ hookeanPerturbation F y i j) x (e d) = _
  rw [hdiff.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, Finset.sum_add_distrib, Matrix.of_apply,
    Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply, dx, Fin.sum_univ_three]
  ring

end OldroydB
