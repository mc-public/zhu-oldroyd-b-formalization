module

public import OldroydB.Cauchy
public import OldroydB.SobolevSolutions

/-! # The Cauchy problem: equations + solution class + actual initial trace -/

@[expose] public noncomputable section

namespace OldroydB

/-- Attach the energy class and the initial data to a specified Oldroyd–B equation predicate. -/
def OldroydBCauchy (u₀ : Vector) (τ₀ : Tensor) (equations : SolutionPred) : SolutionPred :=
  fun u τ p ↦ equations u τ p ∧ EnergyPath u τ ∧ HasDataTrace u τ u₀ τ₀

/-- For elasticity the perturbation is used only in the norm. The physical unknown, the
transport equation, the initial trace, and the uniqueness comparison are all for `F`. -/
def HookeanCauchy (u₀ : Vector) (F₀ : Tensor) (equations : SolutionPred) : SolutionPred :=
  fun u F p ↦ equations u F p ∧ EnergyPath u (fun t ↦ fromIdentity (F t)) ∧
    HasDataTrace u F u₀ F₀

end OldroydB
