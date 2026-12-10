module

public import OldroydB.Commutator
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Pointwise transport identities for the projected stress commutator -/

public section

namespace OldroydB

open scoped BigOperators

/-- With symmetric partial derivatives of `q`, transport of `q` equals the gradient of
`u · q` minus the contraction in which the derivative falls on `u`. -/
theorem advectVector_eq_grad_sub_of_dx_eq (u q : Vector)
    (hu : ∀ k : I3, Differentiable ℝ (fun x ↦ u x k))
    (hq : ∀ k : I3, Differentiable ℝ (fun x ↦ q x k))
    (hcurl : ∀ i k : I3, dx i (fun x ↦ q x k) = dx k (fun x ↦ q x i)) :
    advectVector u q = gradScalar (fun x ↦ ∑ k : I3, u x k * q x k) -
      gradientLongitudinalContraction u q := by
  funext x i
  have hderiv (k : I3) : HasFDerivAt (fun y ↦ u y k * q y k)
      (u x k • fderiv ℝ (fun y ↦ q y k) x + q x k • fderiv ℝ (fun y ↦ u y k) x) x :=
    (hu k x).hasFDerivAt.mul (hq k x).hasFDerivAt
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) (fun k _ ↦ hderiv k)
  have hprod : dx i (fun y ↦ ∑ k : I3, u y k * q y k) x =
      ∑ k : I3, (u x k * dx i (fun y ↦ q y k) x + q x k * dx i (fun y ↦ u y k) x) := by
    unfold dx
    rw [hsum.fderiv]
    simp only [Fin.sum_univ_three, add_apply, smul_apply, smul_eq_mul]
  change (∑ k : I3, u x k * dx k (fun y ↦ q y i) x) =
    dx i (fun y ↦ ∑ k : I3, u y k * q y k) x - ∑ k : I3, dx i (fun y ↦ u y k) x * q x k
  rw [hprod, Finset.sum_add_distrib]
  have hswap : (∑ k : I3, q x k * dx i (fun y ↦ u y k) x) =
      ∑ k : I3, dx i (fun y ↦ u y k) x * q x k :=
    Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)
  rw [hswap, add_sub_cancel_right]
  exact Finset.sum_congr rfl (fun k _ ↦ by rw [hcurl i k])

/-- Mixed second partials of a `C²` scalar field commute. -/
private lemma dx_dx_comm {g : Scalar} (hg : ContDiff ℝ 2 g) (j k : I3) (x : X) :
    dx j (dx k g) x = dx k (dx j g) x := by
  have hL : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hs : IsSymmSndFDerivAt ℝ g x := hg.contDiffAt.isSymmSndFDerivAt (by norm_num)
  have key : ∀ p q : I3, dx p (dx q g) x = fderiv ℝ (fderiv ℝ g) x (e p) (e q) := by
    intro p q
    show fderiv ℝ (fun y ↦ fderiv ℝ g y (e q)) x (e p) = fderiv ℝ (fderiv ℝ g) x (e p) (e q)
    rw [fderiv_clm_apply hL (differentiableAt_const (e q))]
    simp
  rw [key j k, hs.eq (e j) (e k), ← key k j]

private lemma dx_finset_sum (j : I3) (F : I3 → Scalar) (x : X)
    (hF : ∀ k, DifferentiableAt ℝ (F k) x) :
    dx j (fun y ↦ ∑ k, F k y) x = ∑ k, dx j (F k) x := by
  have h : (fun y ↦ ∑ k, F k y) = ∑ k, F k := by
    funext y
    simp
  rw [h]
  show fderiv ℝ (∑ k, F k) x (e j) = ∑ k, fderiv ℝ (F k) x (e j)
  rw [fderiv_sum (fun k _ ↦ hF k)]
  simp

private lemma dx_sum_mul (a w : I3 → Scalar) (j : I3) (x : X)
    (ha : ∀ k, DifferentiableAt ℝ (a k) x) (hw : ∀ k, DifferentiableAt ℝ (w k) x) :
    dx j (fun y ↦ ∑ k, a k y * w k y) x =
      ∑ k, (a k x * dx j (w k) x + w k x * dx j (a k) x) := by
  rw [dx_finset_sum j (fun k y ↦ a k y * w k y) x (fun k ↦ (ha k).mul (hw k))]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  show (fderiv ℝ (fun y ↦ a k y * w k y) x) (e j) = _
  rw [fderiv_fun_mul (ha k) (hw k)]
  simp only [add_apply, smul_apply, smul_eq_mul, dx]

private lemma divTensor_advectTensor_aux (a b : I3 → Scalar) (x : X)
    (ha : ∀ k, ContDiff ℝ 1 (a k)) (hb : ∀ j, ContDiff ℝ 2 (b j)) :
    (∑ j, dx j (fun y ↦ ∑ k, a k y * dx k (b j) y) x) =
      (∑ j, ∑ k, dx j (a k) x * dx k (b j) x) +
        ∑ k, a k x * dx k (fun y ↦ ∑ j, dx j (b j) y) x := by
  have haD : ∀ k, DifferentiableAt ℝ (a k) x :=
    fun k ↦ ((ha k).differentiable (by norm_num)).differentiableAt
  have hbD : ∀ j k, DifferentiableAt ℝ (fun y ↦ dx k (b j) y) x := by
    intro j k
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ (b j)) x :=
      (hb j).contDiffAt.fderiv_right (m := 1) (by norm_num)
    exact (h1.clm_apply (contDiffAt_const (c := e k))).differentiableAt (by norm_num)
  have hL : (∑ j, dx j (fun y ↦ ∑ k, a k y * dx k (b j) y) x) =
      ∑ j, ∑ k, (a k x * dx j (dx k (b j)) x + dx k (b j) x * dx j (a k) x) := by
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    exact dx_sum_mul a (fun k ↦ dx k (b j)) j x haD (fun k ↦ hbD j k)
  have hR (k : I3) : dx k (fun y ↦ ∑ j, dx j (b j) y) x = ∑ j, dx k (dx j (b j)) x :=
    dx_finset_sum k (fun j ↦ dx j (b j)) x (fun j ↦ hbD j j)
  have hA : (∑ j, ∑ k, a k x * dx j (dx k (b j)) x) =
      ∑ k, a k x * dx k (fun y ↦ ∑ j, dx j (b j) y) x := by
    rw [Finset.sum_comm]
    calc
      (∑ k, ∑ j, a k x * dx j (dx k (b j)) x) = ∑ k, ∑ j, a k x * dx k (dx j (b j)) x := by
        refine Finset.sum_congr rfl (fun k _ ↦ Finset.sum_congr rfl (fun j _ ↦ ?_))
        rw [dx_dx_comm (hb j) j k x]
      _ = ∑ k, (a k x * ∑ j, dx k (dx j (b j)) x) := by
        refine Finset.sum_congr rfl (fun k _ ↦ ?_)
        rw [Finset.mul_sum]
      _ = ∑ k, a k x * dx k (fun y ↦ ∑ j, dx j (b j) y) x := by simp only [hR]
  have hB : (∑ j, ∑ k, dx k (b j) x * dx j (a k) x) =
      ∑ j, ∑ k, dx j (a k) x * dx k (b j) x := by
    refine Finset.sum_congr rfl (fun j _ ↦ Finset.sum_congr rfl (fun k _ ↦ ?_))
    rw [mul_comm]
  calc
    (∑ j, dx j (fun y ↦ ∑ k, a k y * dx k (b j) y) x) =
        ∑ j, ∑ k, (a k x * dx j (dx k (b j)) x + dx k (b j) x * dx j (a k) x) := hL
    _ = (∑ j, ∑ k, a k x * dx j (dx k (b j)) x) +
        ∑ j, ∑ k, dx k (b j) x * dx j (a k) x := by simp only [Finset.sum_add_distrib]
    _ = (∑ k, a k x * dx k (fun y ↦ ∑ j, dx j (b j) y) x) +
        ∑ j, ∑ k, dx j (a k) x * dx k (b j) x := by rw [hA, hB]
    _ = _ := by rw [add_comm]

/-- The divergence product rule in Zhu (3.3), with no incompressibility or symmetry needed. -/
theorem divTensor_advectTensor (u : Vector) (τ : Tensor)
    (hu : ∀ k : I3, ContDiff ℝ 1 (fun x ↦ u x k))
    (hτ : ∀ i j : I3, ContDiff ℝ 2 (fun x ↦ τ x i j)) :
    divTensor (advectTensor u τ) =
      gradientStressContraction u τ + advectVector u (divTensor τ) := by
  funext x i
  simp only [divTensor, advectTensor, advectVector, advectScalar, gradientStressContraction,
    Matrix.of_apply, Pi.add_apply]
  exact divTensor_advectTensor_aux (fun k y ↦ u y k) (fun j z ↦ τ z i j) x
    (fun k ↦ hu k) (fun j ↦ hτ i j)

/-- One derivative of a `C²` stress leaves a `C¹` vector field. -/
theorem contDiff_one_divTensor {τ : Tensor} (hτ : ∀ i j : I3, ContDiff ℝ 2 (fun x ↦ τ x i j))
    (i : I3) : ContDiff ℝ 1 (fun x ↦ divTensor τ x i) := by
  have hc (j : I3) : ContDiff ℝ 1 (dx j (fun x ↦ τ x i j)) :=
    ((hτ i j).fderiv_right (by norm_num)).clm_apply contDiff_const
  simpa only [divTensor, Fin.sum_univ_three] using ((hc 0).add (hc 1)).add (hc 2)

/-- Transport is linear in its differentiated argument. -/
theorem advectVector_sub (u v w : Vector)
    (hv : ∀ i : I3, Differentiable ℝ (fun x ↦ v x i))
    (hw : ∀ i : I3, Differentiable ℝ (fun x ↦ w x i)) :
    advectVector u (v - w) = advectVector u v - advectVector u w := by
  funext x i
  have hd (j : I3) : dx j (fun y ↦ v y i - w y i) x =
      dx j (fun y ↦ v y i) x - dx j (fun y ↦ w y i) x := by
    unfold dx
    rw [fderiv_fun_sub (hv i x) (hw i x), sub_apply]
  simp only [advectVector, advectScalar, Pi.sub_apply, hd, mul_sub, Finset.sum_sub_distrib]

end OldroydB
