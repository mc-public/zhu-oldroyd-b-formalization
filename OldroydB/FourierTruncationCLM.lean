module

public import OldroydB.FourierTruncation

/-! # The frequency truncation as a continuous linear operator

The spectral formula of `OldroydB.FourierTruncation` identifies `freqTrunc R` with pointwise
multiplication by the indicator of the closed frequency ball `B_R`. We upgrade this operation
to a continuous complex-linear operator `freqTruncCLM R`, whose operator norm is at most one,
and study its fixed-point set. The band-limited closed submodule `bandLimited R` is defined as
`ker (freqTruncCLM R - id)`; it is closed and complete, hence can serve as the Banach space for
a Friedrichs ODE. We take no limit `R → ∞` and assert no existence theorem. -/

@[expose] public noncomputable section

namespace OldroydB

open MeasureTheory
open scoped FourierTransform

/-- The indicator of a set distributes over pointwise sums. -/
private lemma indicator_add_eq (s : Set X) (f g : X → ℂ) :
    s.indicator (f + g) = s.indicator f + s.indicator g := by
  funext x
  by_cases hx : x ∈ s <;> simp [Set.indicator, hx]

/-- The indicator of a set is homogeneous over complex scalars. -/
private lemma indicator_smul_eq (s : Set X) (c : ℂ) (f : X → ℂ) :
    s.indicator (c • f) = c • s.indicator f := by
  funext x
  by_cases hx : x ∈ s <;> simp [Set.indicator, hx]

/-- Frequency truncation is additive. -/
theorem freqTrunc_add (R : ℝ) (g h : ComplexL2) :
    freqTrunc R (g + h) = freqTrunc R g + freqTrunc R h := by
  apply Lp.ext
  calc ⇑(freqTrunc R (g + h))
      =ᵐ[volume] (freqBall R).indicator ⇑(g + h) := freqTrunc_apply_ae R (g + h)
    _ =ᵐ[volume] (freqBall R).indicator (⇑g + ⇑h) := by
        filter_upwards [Lp.coeFn_add g h] with x hx
        simp only [Set.indicator, hx]
    _ =ᵐ[volume] (freqBall R).indicator ⇑g + (freqBall R).indicator ⇑h :=
        (indicator_add_eq (freqBall R) ⇑g ⇑h).eventuallyEq
    _ =ᵐ[volume] ⇑(freqTrunc R g) + ⇑(freqTrunc R h) := by
        filter_upwards [freqTrunc_apply_ae R g, freqTrunc_apply_ae R h] with x hx hy
        simp only [Pi.add_apply, hx, hy]
    _ =ᵐ[volume] ⇑(freqTrunc R g + freqTrunc R h) := (Lp.coeFn_add _ _).symm

/-- Frequency truncation is complex-homogeneous. -/
theorem freqTrunc_smul (R : ℝ) (c : ℂ) (g : ComplexL2) :
    freqTrunc R (c • g) = c • freqTrunc R g := by
  apply Lp.ext
  calc ⇑(freqTrunc R (c • g))
      =ᵐ[volume] (freqBall R).indicator ⇑(c • g) := freqTrunc_apply_ae R (c • g)
    _ =ᵐ[volume] (freqBall R).indicator (c • ⇑g) := by
        filter_upwards [Lp.coeFn_smul c g] with x hx
        simp only [Set.indicator, hx]
    _ =ᵐ[volume] c • (freqBall R).indicator ⇑g :=
        (indicator_smul_eq (freqBall R) c ⇑g).eventuallyEq
    _ =ᵐ[volume] c • ⇑(freqTrunc R g) := by
        filter_upwards [freqTrunc_apply_ae R g] with x hx
        simp only [Pi.smul_apply, hx]
    _ =ᵐ[volume] ⇑(c • freqTrunc R g) := (Lp.coeFn_smul c (freqTrunc R g)).symm

/-- Frequency truncation as a complex-linear map. -/
def freqTruncₗ (R : ℝ) : ComplexL2 →ₗ[ℂ] ComplexL2 where
  toFun := freqTrunc R
  map_add' := freqTrunc_add R
  map_smul' := freqTrunc_smul R

/-- Frequency truncation as a continuous complex-linear operator. -/
def freqTruncCLM (R : ℝ) : ComplexL2 →L[ℂ] ComplexL2 :=
  (freqTruncₗ R).mkContinuous 1 fun g ↦ by
    simpa [freqTruncₗ] using norm_freqTrunc_le R g

@[simp]
theorem freqTruncCLM_apply (R : ℝ) (g : ComplexL2) :
    freqTruncCLM R g = freqTrunc R g := by
  rw [freqTruncCLM, LinearMap.mkContinuous_apply]
  rfl

/-- The operator norm of the frequency truncation is at most one. -/
theorem norm_freqTruncCLM_le (R : ℝ) : ‖freqTruncCLM R‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g ↦ ?_
  rw [freqTruncCLM_apply]
  simpa using norm_freqTrunc_le R g

/-- The frequency truncation is idempotent as an operator. -/
theorem freqTruncCLM_idem (R : ℝ) (g : ComplexL2) :
    freqTruncCLM R (freqTruncCLM R g) = freqTruncCLM R g := by
  simp only [freqTruncCLM_apply, freqTrunc_idem]

/-- The band-limited submodule: the kernel of the continuous operator `freqTruncCLM R - id`,
equivalently the set of spectra fixed by the frequency truncation. -/
def bandLimited (R : ℝ) : Submodule ℂ ComplexL2 :=
  (freqTruncCLM R - ContinuousLinearMap.id ℂ ComplexL2).ker

/-- Membership in the band-limited submodule is the fixed-point equation. -/
theorem mem_bandLimited_iff (R : ℝ) (f : ComplexL2) :
    f ∈ bandLimited R ↔ freqTrunc R f = f := by
  change (freqTruncCLM R - ContinuousLinearMap.id ℂ ComplexL2) f = 0 ↔ freqTrunc R f = f
  rw [sub_apply, freqTruncCLM_apply, ContinuousLinearMap.id_apply, sub_eq_zero]

/-- The band-limited submodule is closed: it is the kernel of a continuous linear map. -/
theorem isClosed_bandLimited (R : ℝ) : IsClosed (bandLimited R : Set ComplexL2) :=
  ContinuousLinearMap.isClosed_ker (freqTruncCLM R - ContinuousLinearMap.id ℂ ComplexL2)

/-- The band-limited submodule is complete, being a closed subspace of a Banach space. -/
instance completeSpace_bandLimited (R : ℝ) : CompleteSpace (bandLimited R) :=
  (inferInstance : CompleteSpace ((freqTruncCLM R - ContinuousLinearMap.id ℂ ComplexL2).ker))

/-- A spectrum in the band-limited submodule is fixed by the truncation operator. -/
theorem freqTruncCLM_eq_self_of_mem {R : ℝ} {f : ComplexL2} (hf : f ∈ bandLimited R) :
    freqTruncCLM R f = f := by
  rw [freqTruncCLM_apply]
  exact (mem_bandLimited_iff R f).1 hf

/-- The frequency truncation maps every spectrum into the band-limited submodule. -/
theorem freqTruncCLM_mem_bandLimited (R : ℝ) (f : ComplexL2) :
    freqTruncCLM R f ∈ bandLimited R :=
  (mem_bandLimited_iff R (freqTruncCLM R f)).2 (by
    rw [freqTruncCLM_apply]
    exact freqTrunc_idem R f)

end OldroydB
