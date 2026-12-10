module

public import OldroydB.Model
public import OldroydB.HookeanReduction
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# The classical Hookean reduction `(2.1) → (2.2)`

This module proves the forward change of variables of Zhu, arXiv:1708.06172v2, TeX 235–250:
a classical solution `(u, F, p)` of the Hookean system on `Ioc 0 T` yields a classical
solution `(u, G, p)` of the Oldroyd–B system with `G = FFᵀ - I` and parameters
`(μ, μ₁, μ₂, b) = (1, 1, 2, -1)` and no damping (`a = 0`).

The proof is split into independent algebraic and analytic pieces:

* the matrix identity `qMat (-1) G A = -(A G + G Aᵀ)` and the time and space product rules
  for `G` (already in `OldroydB.HookeanReduction`);
* the constitutive identity, obtained from the deformation equation and the matrix algebra
  of `FFᵀ`;
* the transfer of `ClassicalRegularityOn` from `F` to `G` (matrix products of jointly
  continuous entries);
* the momentum right-hand side, since `div(FFᵀ - I) = div(FFᵀ)`.

No inverse of `F ↦ FFᵀ` is used, and no extra restriction on `F` (div–curl, determinant,
or invertibility) is imposed.
-/

@[expose] public noncomputable section

namespace OldroydB

open Set
open scoped BigOperators

/-! ## Matrix identities for `G = FFᵀ - I` -/

/-- The Hookean perturbation is a symmetric matrix, since `(FFᵀ)ᵀ = FFᵀ`. -/
private lemma hookeanPerturbation_transpose (F : Tensor) (x : X) :
    (hookeanPerturbation F x).transpose = hookeanPerturbation F x := by
  simp only [hookeanPerturbation, hookeanStress, hookeanGram, Matrix.transpose_sub,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one]

/-- `G = FFᵀ - I` is symmetric pointwise. -/
private lemma hookeanPerturbation_symmetric (F : Tensor) (x : X) (i j : I3) :
    hookeanPerturbation F x i j = hookeanPerturbation F x j i := by
  have h := hookeanPerturbation_transpose F x
  have hij := congrArg (fun M => M i j) h.symm
  simpa only [Matrix.transpose_apply] using hij

/-- The divergence of `FFᵀ - I` agrees with that of `FFᵀ`: the constant identity has zero
spatial derivatives. -/
private lemma divTensor_hookeanPerturbation (F : Tensor) (x : X) (i : I3) :
    divTensor (hookeanPerturbation F) x i = divTensor (hookeanStress F) x i := by
  simp only [divTensor, dx, hookeanPerturbation, hookeanStress, hookeanGram,
    Matrix.sub_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fderiv_sub_const]

/-- The advective derivative of `G = FFᵀ - I` obeys the product rule: transport commutes
with matrix multiplication. -/
private lemma advectTensor_hookeanPerturbation (u : Vector) (F : Tensor) {x : X}
    (hF : ∀ a k : I3, DifferentiableAt ℝ (fun y ↦ F y a k) x) (i j : I3) :
    advectTensor u (hookeanPerturbation F) x i j =
      (advectTensor u F x * (F x).transpose +
        F x * (advectTensor u F x).transpose) i j := by
  have hdx : ∀ l : I3, dx l (fun y ↦ hookeanPerturbation F y i j) x =
      ((Matrix.of fun a k ↦ dx l (fun y ↦ F y a k) x) * (F x).transpose +
        F x * (Matrix.of fun a k ↦ dx l (fun y ↦ F y a k) x).transpose) i j :=
    fun l ↦ dx_hookeanPerturbation hF l i j
  simp only [advectTensor, advectScalar, Matrix.of_apply, hdx, Matrix.add_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  ring

/-- The constitutive identity for `G = FFᵀ - I`: the deformation equation turns the
material derivative of `G` into `A G + G Aᵀ + A + Aᵀ = A G + G Aᵀ + 2D`, and
`qMat (-1) G A = -(A G + G Aᵀ)` cancels the transport terms. -/
private lemma hookeanPerturbation_constitutive
    {J : Set ℝ} {u : ℝ → Vector} {F : ℝ → Tensor} {t : ℝ} {x : X} {i j : I3}
    (hJ : UniqueDiffWithinAt ℝ J t)
    (hFt : ∀ a k : I3, DifferentiableAt ℝ (fun y ↦ F t y a k) x)
    (hF : ∀ a k : I3, DifferentiableWithinAt ℝ (fun s ↦ F s x a k) J t)
    (hdef : ∀ a k : I3, dtOn J (fun s y ↦ F s y a k) t x +
        advectScalar (u t) (fun y ↦ F t y a k) x = (gradVelocity (u t) x * F t x) a k) :
    dtOn J (fun s y ↦ hookeanPerturbation (F s) y i j) t x +
      advectTensor (u t) (hookeanPerturbation (F t)) x i j +
      objectiveQ (-1) (hookeanPerturbation (F t)) (u t) x i j =
      2 * strain (u t) x i j := by
  set Ft : M := F t x
  set A : M := gradVelocity (u t) x with hA
  set D : M := Matrix.of fun a k ↦ dtOn J (fun s y ↦ F s y a k) t x
  set Adv : M := advectTensor (u t) (F t) x
  have hdt : dtOn J (fun s y ↦ hookeanPerturbation (F s) y i j) t x =
      (D * Ft.transpose + Ft * D.transpose) i j := by
    simpa only [D, Ft] using dtOn_hookeanPerturbation hJ hF i j
  have hadv : advectTensor (u t) (hookeanPerturbation (F t)) x i j =
      (Adv * Ft.transpose + Ft * Adv.transpose) i j := by
    simpa only [Adv, Ft] using advectTensor_hookeanPerturbation (u t) (F t) hFt i j
  have hDAdv : D + Adv = A * Ft := by
    ext a k
    simpa only [D, Adv, A, Ft, Matrix.add_apply, Matrix.of_apply, advectTensor] using hdef a k
  have hD : D = A * Ft - Adv := by
    rw [← hDAdv]
    abel
  have hG : hookeanPerturbation (F t) x = Ft * Ft.transpose - 1 := by
    simp only [hookeanPerturbation, hookeanStress, hookeanGram, Ft]
  have hmain : (D * Ft.transpose + Ft * D.transpose) +
      (Adv * Ft.transpose + Ft * Adv.transpose) -
      (A * (Ft * Ft.transpose - 1) + (Ft * Ft.transpose - 1) * A.transpose) =
      A + A.transpose := by
    rw [hD]
    simp only [Matrix.transpose_sub, Matrix.transpose_mul]
    noncomm_ring
  have hleft : (D * Ft.transpose + Ft * D.transpose) i j +
      (Adv * Ft.transpose + Ft * Adv.transpose) i j +
      (-(A * (Ft * Ft.transpose - 1) + (Ft * Ft.transpose - 1) * A.transpose)) i j =
      (A + A.transpose) i j := by
    have h := congrArg (fun M : M => M i j) hmain
    simpa only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, sub_eq_add_neg] using h
  have hsym : 2 * strain (u t) x i j = (A + A.transpose) i j := by
    simp only [strain, symPart, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hdt, hadv]
  simp only [objectiveQ]
  rw [← hA, hG, qMat_neg_one]
  rw [hleft, hsym]

/-! ## Jointly continuous entries -/

/-- A finite sum of jointly continuous scalar functions is jointly continuous. -/
private lemma continuousOn_finset_sum {ι Z : Type*} [TopologicalSpace Z] {s : Set Z}
    {f : ι → Z → ℝ} (u : Finset ι) (h : ∀ k ∈ u, ContinuousOn (f k) s) :
    ContinuousOn (fun z => ∑ k ∈ u, f k z) s := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : Z => (0 : ℝ)) s)
  | insert a u ha ih =>
      simp only [Finset.sum_insert ha]
      have h' := (h a (Finset.mem_insert_self a u)).add
        (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
      refine ContinuousOn.congr h' ?_
      intro z hz
      rfl

/-- Entrywise joint continuity of a matrix product. -/
private lemma continuousOn_matrix_mul {Z : Type*} [TopologicalSpace Z] {s : Set Z}
    {A B : Z → M} (hA : ∀ i k, ContinuousOn (fun z => A z i k) s)
    (hB : ∀ k j, ContinuousOn (fun z => B z k j) s) (i j : I3) :
    ContinuousOn (fun z => (A z * B z) i j) s := by
  simp only [Matrix.mul_apply]
  exact continuousOn_finset_sum _ fun k _ => (hA i k).mul (hB k j)

/-- Entrywise joint continuity of a matrix sum. -/
private lemma continuousOn_matrix_add {Z : Type*} [TopologicalSpace Z] {s : Set Z}
    {A B : Z → M} (hA : ∀ i j, ContinuousOn (fun z => A z i j) s)
    (hB : ∀ i j, ContinuousOn (fun z => B z i j) s) (i j : I3) :
    ContinuousOn (fun z => (A z + B z) i j) s := by
  have h := (hA i j).add (hB i j)
  refine ContinuousOn.congr h ?_
  intro z hz
  rfl

/-- Entrywise joint continuity of a matrix difference. -/
private lemma continuousOn_matrix_sub {Z : Type*} [TopologicalSpace Z] {s : Set Z}
    {A B : Z → M} (hA : ∀ i j, ContinuousOn (fun z => A z i j) s)
    (hB : ∀ i j, ContinuousOn (fun z => B z i j) s) (i j : I3) :
    ContinuousOn (fun z => (A z - B z) i j) s := by
  have h := (hA i j).sub (hB i j)
  refine ContinuousOn.congr h ?_
  intro z hz
  rfl

/-- Entrywise joint continuity of a matrix transpose. -/
private lemma continuousOn_matrix_transpose {Z : Type*} [TopologicalSpace Z] {s : Set Z}
    {A : Z → M} (hA : ∀ i j, ContinuousOn (fun z => A z i j) s) (i j : I3) :
    ContinuousOn (fun z => (A z).transpose i j) s := by
  simpa only [Matrix.transpose_apply] using hA j i

/-- Entrywise joint continuity of the identity matrix. -/
private lemma continuousOn_matrix_one {Z : Type*} [TopologicalSpace Z] {s : Set Z} (i j : I3) :
    ContinuousOn (fun _ : Z => (1 : M) i j) s := continuousOn_const

/-! ## Regularity of `G = FFᵀ - I` -/

/-- `ClassicalRegularityOn` transfers from `F` to `G = FFᵀ - I`: products and finite sums of
jointly continuous entries are jointly continuous, and the time and space derivatives of `G`
are the matrix products given by the two product rules. -/
private lemma classicalRegularityOn_hookeanPerturbation
    {J : Set ℝ} {u : ℝ → Vector} {F : ℝ → Tensor} {p : ℝ → Scalar}
    (h : ClassicalRegularityOn J u F p)
    (hJ : ∀ t ∈ J, UniqueDiffWithinAt ℝ J t) :
    ClassicalRegularityOn J u (fun t => hookeanPerturbation (F t)) p := by
  let cyl : Set (ℝ × X) := {z | z.1 ∈ J}
  let Fm : ℝ × X → M := fun z => F z.1 z.2
  let Dm : ℝ × X → M := fun z => Matrix.of fun a k => dtOn J (fun s y => F s y a k) z.1 z.2
  let Sm : I3 → ℝ × X → M :=
    fun l z => Matrix.of fun a k => dx l (fun y => F z.1 y a k) z.2
  have hFm : ∀ a k, ContinuousOn (fun z => Fm z a k) cyl :=
    fun a k => (h.tensor_space a k).continuous
  have hDm : ∀ a k, ContinuousOn (fun z => Dm z a k) cyl :=
    fun a k => (h.tensor_time a k).continuous_partial
  have hSm : ∀ l a k, ContinuousOn (fun z => Sm l z a k) cyl :=
    fun l a k => (h.tensor_space a k).continuous_partial l
  have hFF : ∀ i j, ContinuousOn (fun z => (Fm z * (Fm z).transpose) i j) cyl :=
    fun i j => continuousOn_matrix_mul hFm (fun k j => continuousOn_matrix_transpose hFm k j) i j
  have hG : ∀ i j, ContinuousOn (fun z => (Fm z * (Fm z).transpose - 1) i j) cyl :=
    fun i j => continuousOn_matrix_sub hFF (fun i j => continuousOn_matrix_one i j) i j
  have hDD : ∀ i j, ContinuousOn
      (fun z => (Dm z * (Fm z).transpose + Fm z * (Dm z).transpose) i j) cyl := by
    intro i j
    exact continuousOn_matrix_add
      (fun i j =>
        continuousOn_matrix_mul hDm (fun k j => continuousOn_matrix_transpose hFm k j) i j)
      (fun i j =>
        continuousOn_matrix_mul hFm (fun k j => continuousOn_matrix_transpose hDm k j) i j)
      i j
  have hSS : ∀ l i j, ContinuousOn
      (fun z => (Sm l z * (Fm z).transpose + Fm z * (Sm l z).transpose) i j) cyl := by
    intro l i j
    exact continuousOn_matrix_add
      (fun i j =>
        continuousOn_matrix_mul (hSm l) (fun k j => continuousOn_matrix_transpose hFm k j) i j)
      (fun i j =>
        continuousOn_matrix_mul hFm (fun k j => continuousOn_matrix_transpose (hSm l) k j) i j)
      i j
  refine
    { velocity_time := h.velocity_time
      velocity_space := h.velocity_space
      velocity_second_space := h.velocity_second_space
      pressure_space := h.pressure_space
      tensor_time := ?_
      tensor_space := ?_ }
  · intro i j
    refine { differentiable := ?_, continuous_partial := ?_ }
    · intro t ht x
      have hsum : DifferentiableWithinAt ℝ
          (fun s => ∑ k : I3, F s x i k * F s x j k) J t :=
        DifferentiableWithinAt.fun_sum (u := Finset.univ) fun k _ =>
          ((h.tensor_time i k).differentiable t ht x).mul
            ((h.tensor_time j k).differentiable t ht x)
      have hgram : DifferentiableWithinAt ℝ
          (fun s => (F s x * (F s x).transpose) i j - (1 : M) i j) J t := by
        simpa only [Matrix.mul_apply, Matrix.transpose_apply] using
          hsum.sub_const ((1 : M) i j)
      simpa only [hookeanPerturbation, hookeanStress, hookeanGram, Matrix.sub_apply] using hgram
    · refine ContinuousOn.congr (hDD i j) ?_
      intro z hz
      simpa only [Dm, Fm] using
        dtOn_hookeanPerturbation (hJ z.1 hz)
          (fun a k => (h.tensor_time a k).differentiable z.1 hz z.2) i j
  · intro i j
    refine { continuous := ?_, differentiable := ?_, continuous_partial := ?_ }
    · refine ContinuousOn.congr (hG i j) ?_
      intro z hz
      rfl
    · intro t ht
      have hsum : Differentiable ℝ (fun y => ∑ k : I3, F t y i k * F t y j k) :=
        Differentiable.fun_sum (u := Finset.univ) fun k _ =>
          ((h.tensor_space i k).differentiable t ht).mul
            ((h.tensor_space j k).differentiable t ht)
      have hgram : Differentiable ℝ
          (fun y => (F t y * (F t y).transpose) i j - (1 : M) i j) := by
        simpa only [Matrix.mul_apply, Matrix.transpose_apply] using
          hsum.sub_const ((1 : M) i j)
      simpa only [hookeanPerturbation, hookeanStress, hookeanGram, Matrix.sub_apply] using hgram
    · intro l
      refine ContinuousOn.congr (hSS l i j) ?_
      intro z hz
      simpa only [Sm, Fm] using
        dx_hookeanPerturbation (fun a k => (h.tensor_space a k).differentiable z.1 hz z.2) l i j

/-! ## The reduction -/

/-- The forward Hookean change of variables of Zhu (2.1) → (2.2): if `(u, F, p)` is a
classical Hookean solution on `Ioc 0 T`, then `(u, FFᵀ - I, p)` is a classical Oldroyd–B
solution with parameters `(1, 1, 2, -1)` and no damping. This is one direction of the
correspondence, not an inverse for `F ↦ FFᵀ`. -/
theorem hookean_reduction {T : ℝ} (hT : 0 < T) {u : ℝ → Vector} {F : ℝ → Tensor}
    {p : ℝ → Scalar} (h : HookeanClassicalOn (Ioc 0 T) u F p) :
    OldroydBClassicalOn (Ioc 0 T) 1 1 2 (-1) u (fun t ↦ hookeanPerturbation (F t)) p := by
  -- `hT` belongs to the source statement: it records that the time interval is
  -- nondegenerate. The pointwise identities below hold for every `t ∈ Ioc 0 T`.
  have : 0 < T := hT
  refine
    { regularity := classicalRegularityOn_hookeanPerturbation h.regularity (uniqueDiffOn_Ioc 0 T)
      equations := ?_
      symmetric := ?_ }
  · refine
      { momentum := ?_
        constitutive := ?_
        incompressible := h.equations.incompressible }
    · intro t ht x i
      have hm := h.equations.momentum t ht x i
      rw [← divTensor_hookeanPerturbation (F t) x i] at hm
      simpa only [one_mul] using hm
    · intro t ht x i j
      have hdef : ∀ a k : I3, dtOn (Ioc 0 T) (fun s y ↦ F s y a k) t x +
          advectScalar (u t) (fun y ↦ F t y a k) x = (gradVelocity (u t) x * F t x) a k :=
        fun a k => h.equations.deformation t ht x a k
      have hFt : ∀ a k : I3, DifferentiableAt ℝ (fun y ↦ F t y a k) x :=
        fun a k => (h.regularity.tensor_space a k).differentiable t ht x
      have hF : ∀ a k : I3, DifferentiableWithinAt ℝ (fun s ↦ F s x a k) (Ioc 0 T) t :=
        fun a k => (h.regularity.tensor_time a k).differentiable t ht x
      have hJ : UniqueDiffWithinAt ℝ (Ioc 0 T) t := uniqueDiffOn_Ioc 0 T t ht
      have hcon := hookeanPerturbation_constitutive hJ hFt hF hdef (i := i) (j := j)
      simpa only [zero_mul, add_zero] using hcon
  · intro t ht x i j
    exact hookeanPerturbation_symmetric (F t) x i j

end OldroydB
