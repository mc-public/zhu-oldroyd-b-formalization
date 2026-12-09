module

public import OldroydB.Model
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The divergence of the strain of a divergence-free velocity

`divTensor_strain_eq_half_lap` is the pointwise identity `div D(v) = ½ Δv` for a `C²`
divergence-free field: the symmetric part of the gradient contributes the Laplacian, and the
transposed part contributes `∂ᵢ (div v)`, which vanishes. Only pointwise smoothness is used;
no boundary condition, no `L²` hypothesis and no projection enters.
-/

@[expose] public noncomputable section

open scoped BigOperators ContDiff

namespace OldroydB

/-- Mixed second partials of a `C²` scalar field commute. -/
private lemma dx_dx_comm {g : Scalar} (hg : ContDiff ℝ 2 g) (p q : I3) (x : X) :
    dx p (dx q g) x = dx q (dx p g) x := by
  have hL : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hs : IsSymmSndFDerivAt ℝ g x := hg.contDiffAt.isSymmSndFDerivAt (by norm_num)
  have key : ∀ a b : I3, dx a (dx b g) x = fderiv ℝ (fderiv ℝ g) x (e a) (e b) := by
    intro a b
    show fderiv ℝ (fun y => fderiv ℝ g y (e b)) x (e a)
      = fderiv ℝ (fderiv ℝ g) x (e a) (e b)
    rw [fderiv_clm_apply hL (differentiableAt_const (e b))]
    simp
  rw [key p q, hs.eq (e p) (e q), ← key q p]

/-- A coordinate partial of a `C²` field is `C¹`. -/
private lemma contDiff_dx {f : Scalar} (hf : ContDiff ℝ 2 f) (j : I3) :
    ContDiff ℝ 1 (dx j f) := by
  have h := (hf.fderiv_right (m := 1) (by norm_num)).clm_apply
    (contDiff_const (c := e j))
  exact h

/-- A coordinate partial of a `C²` field is differentiable. -/
private lemma differentiableAt_dx {f : Scalar} (hf : ContDiff ℝ 2 f) (j : I3) (x : X) :
    DifferentiableAt ℝ (dx j f) x :=
  ((contDiff_dx hf j).differentiable (by norm_num)).differentiableAt

/-- The derivative of a finite sum of scalar fields. -/
private lemma dx_finset_sum (i : I3) (F : I3 → Scalar) (x : X)
    (hF : ∀ k, DifferentiableAt ℝ (F k) x) :
    dx i (fun y => ∑ k, F k y) x = ∑ k, dx i (F k) x := by
  have h : (fun y => ∑ k, F k y) = ∑ k, F k := by
    funext y
    simp
  rw [h]
  show fderiv ℝ (∑ k, F k) x (e i) = ∑ k, fderiv ℝ (F k) x (e i)
  rw [fderiv_sum (fun k _ => hF k)]
  simp

/-- A coordinate partial is homogeneous. -/
private lemma dx_const_mul (i : I3) (c : ℝ) (f : Scalar) (x : X)
    (hf : DifferentiableAt ℝ f x) :
    dx i (fun y => c * f y) x = c * dx i f x := by
  show (fderiv ℝ (fun y => c * f y) x) (e i) = c * (fderiv ℝ f x) (e i)
  rw [fderiv_const_mul hf c]
  simp only [smul_apply, smul_eq_mul]

/-- A coordinate partial is additive. -/
private lemma dx_add (i : I3) (f g : Scalar) (x : X) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    dx i (fun y => f y + g y) x = dx i f x + dx i g x := by
  show (fderiv ℝ (f + g) x) (e i) = dx i f x + dx i g x
  rw [fderiv_add hf hg]
  rfl

/-- A coordinate partial of `(1/2)(f + g)`. -/
private lemma dx_half_add (i : I3) (f g : Scalar) (x : X) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    dx i (fun y => (1 / 2 : ℝ) * (f y + g y)) x
      = (1 / 2 : ℝ) * (dx i f x + dx i g x) := by
  rw [dx_const_mul i (1 / 2) (fun y => f y + g y) x (hf.add hg), dx_add i f g x hf hg]

/-- Entries of the strain: `D(v)ᵢⱼ = (∂ⱼvᵢ + ∂ᵢvⱼ)/2`. -/
private lemma strain_apply (v : Vector) (y : X) (i j : I3) :
    strain v y i j
      = (1 / 2 : ℝ) * (dx j (fun z => v z i) y + dx i (fun z => v z j) y) := by
  simp only [strain, symPart, gradVelocity, Matrix.of_apply, Matrix.smul_apply,
    Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]

/-- **Divergence of the strain.** For a `C²` divergence-free velocity field the row-wise
divergence of the strain is half the Laplacian. -/
theorem divTensor_strain_eq_half_lap (v : Vector) (hv : ∀ i : I3, ContDiff ℝ 2 (fun x ↦ v x i))
    (hdiv : ∀ x, divVelocity v x = 0) :
    divTensor (strain v) = fun x i ↦ (1 / 2 : ℝ) * lapVelocity v x i := by
  funext x i
  simp only [divTensor, lapVelocity, lapScalar]
  have hterm (j : I3) : dx j (fun y => strain v y i j) x
      = (1 / 2 : ℝ) * (dx j (dx j (fun z => v z i)) x + dx j (dx i (fun z => v z j)) x) := by
    have hfun : (fun y => strain v y i j)
        = fun y => (1 / 2 : ℝ) * (dx j (fun z => v z i) y + dx i (fun z => v z j) y) :=
      funext fun y => strain_apply v y i j
    rw [hfun, dx_half_add j (dx j (fun z => v z i)) (dx i (fun z => v z j)) x
      (differentiableAt_dx (hv i) j x) (differentiableAt_dx (hv j) i x)]
  have hT : (∑ j : I3, dx j (dx i (fun z => v z j)) x) = 0 := by
    have hsym : (∑ j : I3, dx j (dx i (fun z => v z j)) x)
        = ∑ j : I3, dx i (dx j (fun z => v z j)) x :=
      Finset.sum_congr rfl (fun j _ => dx_dx_comm (hv j) j i x)
    rw [hsym]
    have hstep : (∑ j : I3, dx i (dx j (fun z => v z j)) x)
        = dx i (fun y => ∑ j : I3, dx j (fun z => v z j) y) x :=
      (dx_finset_sum i (fun j => dx j (fun z => v z j)) x
        (fun j => differentiableAt_dx (hv j) j x)).symm
    rw [hstep]
    have hdiv' : (fun y => ∑ j : I3, dx j (fun z => v z j) y) = divVelocity v := by
      funext y
      simp only [divVelocity, gradVelocity, Matrix.of_apply]
    rw [hdiv', funext hdiv]
    simp only [dx]
    simp
  calc (∑ j : I3, dx j (fun y => strain v y i j) x)
      = ∑ j : I3, (1 / 2 : ℝ) * (dx j (dx j (fun z => v z i)) x
          + dx j (dx i (fun z => v z j)) x) :=
        Finset.sum_congr rfl (fun j _ => hterm j)
    _ = (1 / 2 : ℝ) * ((∑ j : I3, dx j (dx j (fun z => v z i)) x)
          + ∑ j : I3, dx j (dx i (fun z => v z j)) x) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ = (1 / 2 : ℝ) * ((∑ j : I3, dx j (dx j (fun z => v z i)) x) + 0) := by
        rw [hT]
    _ = (1 / 2 : ℝ) * ∑ j : I3, dx j (dx j (fun z => v z i)) x := by
        rw [add_zero]

/-- Coordinate partials of a `C³` field are `C²`. -/
private lemma contDiff_dx_two {f : Scalar} (hf : ContDiff ℝ 3 f) (j : I3) :
    ContDiff ℝ 2 (dx j f) := by
  have h := (hf.fderiv_right (m := 2) (by norm_num)).clm_apply
    (contDiff_const (c := e j))
  exact h

/-- **Divergence of the Laplacian.** For a `C³` field, `div (Δv) = Δ (div v)`. -/
theorem divVelocity_lapVelocity (v : Vector) (hv : ∀ i : I3, ContDiff ℝ 3 (fun x ↦ v x i)) :
    divVelocity (lapVelocity v) = lapScalar (divVelocity v) := by
  funext x
  have hdiff2 : ∀ i j : I3,
      DifferentiableAt ℝ (dx j (dx j (fun z => v z i))) x := fun i j =>
    ((contDiff_dx (contDiff_dx_two (hv i) j) j).differentiable (by norm_num)).differentiableAt
  have hlap : divVelocity (lapVelocity v) x
      = ∑ i : I3, ∑ j : I3, dx i (dx j (dx j (fun z => v z i))) x := by
    simp only [divVelocity, gradVelocity, lapVelocity, lapScalar, Matrix.of_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact dx_finset_sum i (fun j => dx j (dx j (fun z => v z i))) x (fun j => hdiff2 i j)
  have hswap : ∀ i j : I3, dx i (dx j (dx j (fun z => v z i))) x
      = dx j (dx j (dx i (fun z => v z i))) x := by
    intro i j
    have h1 : dx i (dx j (dx j (fun z => v z i))) x
        = dx j (dx i (dx j (fun z => v z i))) x :=
      dx_dx_comm (contDiff_dx_two (hv i) j) i j x
    have hfun : dx i (dx j (fun w => v w i)) = dx j (dx i (fun w => v w i)) :=
      funext fun y => dx_dx_comm ((hv i).of_le (by norm_num)) i j y
    rw [h1, hfun]
  have hD : ∀ j : I3, (∑ i : I3, dx j (dx j (dx i (fun z => v z i))) x)
      = dx j (dx j (divVelocity v)) x := by
    intro j
    have hd1 : ∀ i : I3, DifferentiableAt ℝ (dx j (dx i (fun z => v z i))) x := fun i =>
      ((contDiff_dx (contDiff_dx_two (hv i) i) j).differentiable (by norm_num)).differentiableAt
    rw [← dx_finset_sum j (fun i => dx j (dx i (fun z => v z i))) x hd1]
    have hfeq : (fun y => ∑ i : I3, dx j (dx i (fun z => v z i)) y)
        = dx j (fun y => ∑ i : I3, dx i (fun z => v z i) y) := by
      funext y
      exact (dx_finset_sum j (fun i => dx i (fun z => v z i)) y
        (fun i => ((contDiff_dx_two (hv i) i).differentiable (by norm_num)).differentiableAt)).symm
    rw [hfeq]
    have hdivfun : (fun y => ∑ i : I3, dx i (fun z => v z i) y) = divVelocity v := by
      funext y
      simp only [divVelocity, gradVelocity, Matrix.of_apply]
    rw [hdivfun]
  calc divVelocity (lapVelocity v) x
      = ∑ i : I3, ∑ j : I3, dx i (dx j (dx j (fun z => v z i))) x := hlap
    _ = ∑ i : I3, ∑ j : I3, dx j (dx j (dx i (fun z => v z i))) x :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hswap i j))
    _ = ∑ j : I3, ∑ i : I3, dx j (dx j (dx i (fun z => v z i))) x := Finset.sum_comm
    _ = ∑ j : I3, dx j (dx j (divVelocity v)) x :=
        Finset.sum_congr rfl (fun j _ => hD j)
    _ = lapScalar (divVelocity v) x := rfl

/-- A coordinate partial of the zero field vanishes. -/
private lemma dx_zero (j : I3) : dx j (fun _ => (0 : ℝ)) = 0 := by
  funext x
  show (fderiv ℝ (fun _ => (0 : ℝ)) x) (e j) = (0 : ℝ)
  rw [fderiv_const_apply]
  rfl

/-- The Laplacian of the zero field vanishes. -/
private lemma lapScalar_zero : lapScalar (fun _ => (0 : ℝ)) = 0 := by
  have h2 : ∀ j : I3, dx j (dx j (fun _ => (0 : ℝ))) = 0 := by
    intro j
    have hfun : dx j (fun _ => (0 : ℝ)) = fun _ => (0 : ℝ) := by
      rw [dx_zero j]
      funext x
      rfl
    rw [hfun]
    exact dx_zero j
  funext x
  show (∑ j : I3, dx j (dx j (fun _ => (0 : ℝ))) x) = 0
  simp only [h2]
  simp

/-- A `C³` divergence-free field has divergence-free Laplacian. -/
theorem divVelocity_lapVelocity_eq_zero (v : Vector)
    (hv : ∀ i : I3, ContDiff ℝ 3 (fun x ↦ v x i)) (hdiv : ∀ x, divVelocity v x = 0) :
    divVelocity (lapVelocity v) = 0 := by
  rw [divVelocity_lapVelocity v hv, funext hdiv, lapScalar_zero]

end OldroydB
