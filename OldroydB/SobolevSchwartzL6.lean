module

public import OldroydB.SobolevL6
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-!
# The homogeneous Sobolev inequality for real Schwartz functions on ℝ³

Compactly supported Schwartz maps are dense in the Schwartz topology. The `L⁶` norm and the
`L²` norm of the gradient are continuous in this topology, so the sharp-exponent estimate on
compact support passes to every Schwartz map with exactly the same constant. No completion in
the homogeneous `H¹` seminorm is required or asserted here.
-/

public noncomputable section

namespace OldroydB

open MeasureTheory Set
open scoped BigOperators ENNReal SchwartzMap

/-- For `1 ≤ p`, the extended `Lᵖ` norm restricts to a continuous function on Schwartz space. -/
theorem continuous_schwartz_eLpNorm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Continuous (fun f : 𝓢(X, F) ↦ eLpNorm f p (volume : Measure X)) := by
  simpa only [SchwartzMap.toLp, Lp.eNorm_toLp] using
    (SchwartzMap.continuous_toLp (E := X) (F := F) (p := p) (μ := volume)).eNorm

/-- The homogeneous `L⁶` estimate holds for arbitrary real Schwartz functions, with the same
constant as for compactly supported `C¹` functions. -/
theorem schwartz_eLpNorm_six_le_mul_eLpNorm_fderiv (f : 𝓢(X, ℝ)) :
    eLpNorm f 6 volume ≤ (sobolevL6Constant : ℝ≥0∞) * eLpNorm (fderiv ℝ f) 2 volume := by
  have : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
  let S : Set 𝓢(X, ℝ) := {g | eLpNorm g 6 volume ≤
    (sobolevL6Constant : ℝ≥0∞) * eLpNorm (fderiv ℝ g) 2 volume}
  have hd : Continuous (fun g : 𝓢(X, ℝ) ↦ eLpNorm (fderiv ℝ g) 2 volume) :=
    (continuous_schwartz_eLpNorm (F := X →L[ℝ] ℝ) 2).comp
      (SchwartzMap.fderivCLM ℝ X ℝ).continuous
  have hc : IsClosed S := isClosed_le (continuous_schwartz_eLpNorm (F := ℝ) 6)
    ((ENNReal.continuous_const_mul (ENNReal.coe_ne_top (r := sobolevL6Constant))).comp hd)
  have hsub : {g : 𝓢(X, ℝ) | HasCompactSupport (g : Scalar)} ⊆ S :=
    fun g hg ↦ eLpNorm_six_le_mul_eLpNorm_fderiv g (g.smooth 1) hg
  exact closure_minimal hsub hc (SchwartzMap.dense_hasCompactSupport f)

/-- Squaring the Schwartz estimate gives the sum of the squared Cartesian `L²` norms of the
partials, with no dimension loss. -/
theorem schwartz_eLpNorm_six_sq_le_mul_sum_dx_two_sq (f : 𝓢(X, ℝ)) :
    eLpNorm f 6 volume ^ 2 ≤ (sobolevL6Constant : ℝ≥0∞) ^ 2 *
      ∑ i : I3, eLpNorm (dx i f) 2 volume ^ 2 := by
  calc
    _ ≤ ((sobolevL6Constant : ℝ≥0∞) * eLpNorm (fderiv ℝ f) 2 volume) ^ 2 :=
      pow_le_pow_left' (schwartz_eLpNorm_six_le_mul_eLpNorm_fderiv f) 2
    _ = _ := by rw [mul_pow, eLpNorm_fderiv_two_sq_eq_sum_dx_two_sq f (f.smooth 1)]

end OldroydB
