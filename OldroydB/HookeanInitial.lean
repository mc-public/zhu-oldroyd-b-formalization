module

public import OldroydB.Cauchy
import Mathlib.Tactic.NoncommRing

/-!
# Hookean initial data: the quadratic perturbation and transpose invariance

For the Hookean perturbation `G = FFᵀ - I` and `U = F - I`, expanding `F = U + I` gives

`G = U + Uᵀ + UUᵀ`,

the quadratic expression used in Remark 2.2 to bound the initial stress `G₀` by the linear
quantity `‖|D|⁻¹U₀‖_{H³}` and its square. This module also records that the small-data norm
`hMinusOne3Tensor` and the underlying `tensorSobolevSq` are invariant under the pointwise
matrix transpose (the nine entries are merely permuted), and that `StressL2` is preserved.

Source: arXiv:1708.06172v2, Remark 2.2. The Sobolev and low-frequency product estimates
needed for the full bound are *not* asserted here; only the algebraic identity and the
transpose invariance are proved.
-/

@[expose] public noncomputable section

namespace OldroydB

open scoped BigOperators ENNReal

/-! ## Pointwise transpose of a tensor -/

/-- Pointwise matrix transpose of a tensor field. Only this pointwise operation is needed;
no matrix-space transpose is introduced. -/
def tensorTranspose (A : Tensor) : Tensor := fun x => (A x).transpose

@[simp]
theorem tensorTranspose_apply (A : Tensor) (x : X) :
    tensorTranspose A x = (A x).transpose := rfl

/-- The pointwise transpose is an involution. -/
theorem tensorTranspose_involutive (A : Tensor) :
    tensorTranspose (tensorTranspose A) = A := by
  funext x
  simp only [tensorTranspose, Matrix.transpose_transpose]

/-- `F - I` commutes with the pointwise transpose. -/
theorem fromIdentity_tensorTranspose (F : Tensor) :
    fromIdentity (tensorTranspose F) = tensorTranspose (fromIdentity F) := by
  funext x
  simp only [fromIdentity, tensorTranspose, Matrix.transpose_sub, Matrix.transpose_one]

/-! ## The quadratic expansion of `G = FFᵀ - I` -/

/-- Pointwise form of `G = U + Uᵀ + UUᵀ` with `U = F - I`. -/
theorem hookeanPerturbation_eq_fromIdentity_apply (F : Tensor) (x : X) :
    hookeanPerturbation F x = fromIdentity F x + (fromIdentity F x).transpose +
      fromIdentity F x * (fromIdentity F x).transpose := by
  have hF : F x = fromIdentity F x + 1 := by
    simpa only [fromIdentity] using (sub_add_cancel (F x) (1 : M)).symm
  simp only [hookeanPerturbation, hookeanStress, hookeanGram]
  rw [hF]
  simp only [Matrix.transpose_add, Matrix.transpose_one]
  noncomm_ring

/-- Tensor form of `G = U + Uᵀ + UUᵀ` with `U = F - I`, where `+` and `*` are pointwise. -/
theorem hookeanPerturbation_eq_fromIdentity (F : Tensor) :
    hookeanPerturbation F = fromIdentity F + tensorTranspose (fromIdentity F) +
      fromIdentity F * tensorTranspose (fromIdentity F) := by
  funext x
  simpa only [Pi.add_apply, Pi.mul_apply, tensorTranspose] using
    hookeanPerturbation_eq_fromIdentity_apply F x

/-! ## Transpose invariance of the small-data norm -/

/-- The `L²` domain condition is invariant under pointwise transpose. -/
theorem stressL2_tensorTranspose (τ : Tensor) :
    StressL2 (tensorTranspose τ) ↔ StressL2 τ := by
  constructor
  · intro h i j
    simpa only [tensorTranspose, Matrix.transpose_apply] using h j i
  · intro h i j
    simpa only [tensorTranspose, Matrix.transpose_apply] using h j i

/-- The matrix spectrum of the pointwise transpose is the transposed spectrum. -/
theorem tensorSpectrum_tensorTranspose (τ : Tensor) (ξ : X) (i j : I3) :
    tensorSpectrum (tensorTranspose τ) ξ i j = tensorSpectrum τ ξ j i := rfl

/-- Reindex the nine-entry squared spectrum by the product swap `(i, j) ↦ (j, i)`. -/
private lemma sum_prod_swap {α : Type*} [Fintype α] (f : α → α → ℝ≥0∞) :
    (∑ ij : α × α, f ij.1 ij.2) = ∑ ij : α × α, f ij.2 ij.1 := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- The weighted spectrum integral is invariant under the pointwise transpose: the entries
are only permuted. -/
theorem spectrumIntegral_tensorTranspose (k : ℕ) (d : ℤ) (τ : Tensor) :
    spectrumIntegral (ι := I3 × I3) k d
        (fun ξ ij => tensorSpectrum (tensorTranspose τ) ξ ij.1 ij.2) =
      spectrumIntegral (ι := I3 × I3) k d
        (fun ξ ij => tensorSpectrum τ ξ ij.1 ij.2) := by
  simp only [spectrumIntegral]
  apply MeasureTheory.lintegral_congr
  intro ξ
  have hsum : (∑ ij : I3 × I3,
        ENNReal.ofReal (‖tensorSpectrum (tensorTranspose τ) ξ ij.1 ij.2‖ ^ 2)) =
      ∑ ij : I3 × I3,
        ENNReal.ofReal (‖tensorSpectrum τ ξ ij.1 ij.2‖ ^ 2) := by
    simp only [tensorSpectrum_tensorTranspose]
    exact (sum_prod_swap (fun i j => ENNReal.ofReal (‖tensorSpectrum τ ξ i j‖ ^ 2))).symm
  rw [hsum]

/-- `‖|D|ᵈ τ‖²_{Hᵏ}` is invariant under the pointwise transpose. -/
theorem tensorSobolevSq_tensorTranspose (k : ℕ) (d : ℤ) (τ : Tensor) :
    tensorSobolevSq k d (tensorTranspose τ) = tensorSobolevSq k d τ := by
  by_cases h : StressL2 τ
  · have ht : StressL2 (tensorTranspose τ) := (stressL2_tensorTranspose τ).mpr h
    unfold tensorSobolevSq
    rw [ite_eq_left ht, ite_eq_left h]
    exact spectrumIntegral_tensorTranspose k d τ
  · have ht : ¬ StressL2 (tensorTranspose τ) :=
      fun ht => h ((stressL2_tensorTranspose τ).mp ht)
    unfold tensorSobolevSq
    rw [ite_eq_right ht, ite_eq_right h]

/-- The small-data norm `‖|D|⁻¹ τ‖_{H³}` is invariant under the pointwise transpose. -/
theorem hMinusOne3Tensor_tensorTranspose (τ : Tensor) :
    hMinusOne3Tensor (tensorTranspose τ) = hMinusOne3Tensor τ := by
  simp only [hMinusOne3Tensor, tensorSobolevSq_tensorTranspose]

/-- The small-data size `dataSize` is invariant in its tensor argument under the pointwise
transpose. -/
theorem dataSize_tensorTranspose (u : Vector) (τ : Tensor) :
    dataSize u (tensorTranspose τ) = dataSize u τ := by
  simp only [dataSize, hMinusOne3Tensor_tensorTranspose]

end OldroydB
