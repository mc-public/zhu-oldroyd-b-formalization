module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Matrix.Basic

/-! # Cartesian fields on the whole Euclidean three-space -/

@[expose] public noncomputable section

namespace OldroydB

abbrev I3 := Fin 3
abbrev X := EuclideanSpace ℝ I3
abbrev V := I3 → ℝ
abbrev M := Matrix I3 I3 ℝ
abbrev Scalar := X → ℝ
abbrev Vector := X → V
abbrev Tensor := X → M

/-- The `i`-th Euclidean coordinate vector. -/
def e (i : I3) : X := EuclideanSpace.single i 1

/-- Classical spatial partial derivative at a differentiability point. -/
def dx (i : I3) (f : Scalar) : Scalar := fun x ↦ fderiv ℝ f x (e i)

end OldroydB
