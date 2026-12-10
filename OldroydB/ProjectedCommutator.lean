module

public import OldroydB.Commutator
import OldroydB.LerayGradient
import OldroydB.TransportIdentities
import Mathlib.Tactic.Abel

/-! # Zhu's projected stress commutator, Proposition 3.1 -/

public section

namespace OldroydB

open MeasureTheory
open scoped BigOperators

/-- The transport commutator after Leray projection, on the whole-space `L²` domain.
The longitudinal field is expressed as `divTensor τ - w`, and no global `L²`
condition on its scalar potential is needed. -/
theorem prop_3_1 (u : Vector) (τ : Tensor) (w : Vector) (h : CommutatorDomain u τ w) :
    ∀ᵐ ξ ∂(volume : Measure X),
      projectedSpectrum (divTensor (advectTensor u τ)) ξ =
        projectedSpectrum (advectVector u w) ξ +
          projectedSpectrum (gradientStressContraction u τ) ξ -
          projectedSpectrum (gradientLongitudinalContraction u (divTensor τ - w)) ξ := by
  let q := divTensor τ - w
  let p : Scalar := fun x ↦ ∑ k : I3, u x k * q x k
  let R := divTensor (advectTensor u τ)
  let U := advectVector u w
  let B := gradientStressContraction u τ
  let C := gradientLongitudinalContraction u q
  have hdiv (i : I3) := contDiff_one_divTensor h.stress_c2 i
  have hq (i : I3) : ContDiff ℝ 1 (fun x ↦ q x i) := (hdiv i).sub (h.projected_c1 i)
  have hp : ContDiff ℝ 1 p := by
    have hmul (k : I3) : ContDiff ℝ 1 (fun x ↦ u x k * q x k) :=
      (h.velocity_c1 k).mul (hq k)
    simpa only [p, Fin.sum_univ_three] using ((hmul 0).add (hmul 1)).add (hmul 2)
  have htransport : advectVector u q = gradScalar p - C :=
    advectVector_eq_grad_sub_of_dx_eq u q
      (fun k ↦ (h.velocity_c1 k).differentiable (by norm_num))
      (fun k ↦ (hq k).differentiable (by norm_num))
      (fun i j ↦ h.projected_div.complement_dx_eq hq i j)
  have hdiff : advectVector u q = advectVector u (divTensor τ) - U :=
    advectVector_sub u (divTensor τ) w
      (fun i ↦ (hdiv i).differentiable (by norm_num))
      (fun i ↦ (h.projected_c1 i).differentiable (by norm_num))
  have hR : R = B + advectVector u (divTensor τ) :=
    divTensor_advectTensor u τ h.velocity_c1 h.stress_c2
  have hgrad : gradScalar p = R - (U + B - C) := by
    calc
      gradScalar p = advectVector u q + C := (eq_sub_iff_add_eq.mp htransport).symm
      _ = R - (U + B - C) := by rw [hdiff, hR]; abel
  have hR₂ : VelocityL2 R := h.div_transport_l2
  have hU₂ : VelocityL2 U := h.transport_projected_l2
  have hB₂ : VelocityL2 B := h.stress_contraction_l2
  have hC₂ : VelocityL2 C := h.longitudinal_contraction_l2
  have hUB₂ : VelocityL2 (U + B) := velocityL2_add hU₂ hB₂
  have hUBC₂ : VelocityL2 (U + B - C) := velocityL2_sub hUB₂ hC₂
  have hg₂ : VelocityL2 (gradScalar p) := by
    rw [hgrad]
    exact velocityL2_sub hR₂ hUBC₂
  filter_upwards [projectedSpectrum_gradScalar_eq_zero p hp hg₂,
    projectedSpectrum_sub hR₂ hUBC₂, projectedSpectrum_sub hUB₂ hC₂,
    projectedSpectrum_add hU₂ hB₂] with ξ hzero hsub hsub' hadd
  rw [hgrad, hsub, hsub', hadd] at hzero
  exact sub_eq_zero.mp hzero

end OldroydB
