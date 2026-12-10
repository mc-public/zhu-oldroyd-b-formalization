module

public import OldroydB.Fields
public import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-! # Testing tempered distributions on compact support -/

public section

namespace OldroydB

open Set
open scoped SchwartzMap

/-- Equality on all compactly supported Schwartz functions suffices for equality of
spatial tempered distributions. -/
theorem tempered_eq_of_compact_tests {T U : 𝓢'(X, ℂ)}
    (h : ∀ ψ : 𝓢(X, ℂ), HasCompactSupport (ψ : X → ℂ) → T ψ = U ψ) : T = U := by
  ext1 ψ
  let C : Set 𝓢(X, ℂ) := {φ | HasCompactSupport (φ : X → ℂ)}
  have hclosed : IsClosed {φ : 𝓢(X, ℂ) | T φ = U φ} := isClosed_eq T.continuous U.continuous
  have hsub : C ⊆ {φ : 𝓢(X, ℂ) | T φ = U φ} := fun x hx ↦ h x hx
  exact closure_minimal hsub hclosed (SchwartzMap.dense_hasCompactSupport ψ)

end OldroydB
