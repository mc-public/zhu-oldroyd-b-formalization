module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The scalar finite-interval argument in Zhu (4.2) -/

public section

namespace OldroydB

open Set

/-- Under (4.1) with small initial energy, continuity prevents reaching twice the threshold.
The argument applies only on the interval on which the energy and estimate are given. -/
theorem bootstrap_4_2 {E : ℝ → ℝ} {T C δ : ℝ} (_hT : 0 ≤ T) (_hC : 0 < C) (hδ : 0 < δ)
    (hsmall : C * Real.sqrt (2 * δ) ≤ 1 / 4) (hstart : E 0 ≤ δ)
    (hcont : ContinuousOn E (Icc 0 T)) (_hnonneg : ∀ t ∈ Icc 0 T, 0 ≤ E t)
    (hest : ∀ t ∈ Icc 0 T, E t ≤ δ + C * E t ^ (3 / 2 : ℝ)) :
    ∀ t ∈ Icc 0 T, E t < 2 * δ := by
  intro t ht
  by_contra! hreach
  have hsub : Icc 0 t ⊆ Icc 0 T := fun _ hs ↦ ⟨hs.1, hs.2.trans ht.2⟩
  have hlevel : 2 * δ ∈ Icc (E 0) (E t) := ⟨hstart.trans (by linarith), hreach⟩
  obtain ⟨s, hs, hs_value⟩ := intermediate_value_Icc ht.1 (hcont.mono hsub) hlevel
  have hpower : (2 * δ) ^ (3 / 2 : ℝ) = 2 * δ * Real.sqrt (2 * δ) := calc
    (2 * δ) ^ (3 / 2 : ℝ) = (2 * δ) ^ (1 + 1 / 2 : ℝ) := by norm_num
    _ = 2 * δ * Real.sqrt (2 * δ) := by
      rw [Real.rpow_add (by positivity), Real.rpow_one, Real.sqrt_eq_rpow]
  have hterm : C * (2 * δ) ^ (3 / 2 : ℝ) ≤ 2 * δ * (1 / 4) := by
    rw [hpower, mul_left_comm C]
    exact mul_le_mul_of_nonneg_left hsmall (by positivity)
  have hb := hest s (hsub hs)
  rw [hs_value] at hb
  linarith only [hδ, hb, hterm]

end OldroydB
