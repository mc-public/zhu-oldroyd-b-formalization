module

public import OldroydB.Energy

/-! # Basic bridges for the Plancherel representatives in the energy norms -/

public section

namespace OldroydB

open MeasureTheory

/-- On its domain, the chosen spectrum is a representative of the `L²` transform. -/
theorem fourierCoord_eq_coe {f : Scalar} (hf : ScalarL2 f) :
    fourierCoord f = ⇑(fourierCoordL2 f hf) := by
  funext ξ
  simp only [fourierCoord, dite_eq_left hf]

private theorem fourierCoord_eq_zero {f : Scalar} (hf : ¬ ScalarL2 f) :
    fourierCoord f = 0 := by
  funext ξ
  simp only [fourierCoord, dite_eq_right hf, Pi.zero_apply]

/-- Changing a scalar field on a null set does not change the chosen spectrum. -/
theorem fourierCoord_congr_ae {f g : Scalar} (h : f =ᵐ[(volume : Measure X)] g) :
    fourierCoord f = fourierCoord g := by
  have hcast : (fun x ↦ (f x : ℂ)) =ᵐ[(volume : Measure X)] (fun x ↦ (g x : ℂ)) :=
    h.mono (fun _ hx ↦ congrArg Complex.ofReal hx)
  by_cases hf : ScalarL2 f
  · have hg : ScalarL2 g := (memLp_congr_ae hcast).mp hf
    rw [fourierCoord_eq_coe hf, fourierCoord_eq_coe hg]
    simp only [fourierCoordL2, MemLp.toLp_congr hf hg hcast]
  · have hg : ¬ ScalarL2 g := fun hg ↦ hf ((memLp_congr_ae hcast).mpr hg)
    rw [fourierCoord_eq_zero hf, fourierCoord_eq_zero hg]

/-- The Fourier representative is in `L²`. Outside the input domain it is the zero function,
not the value of a finite Sobolev norm. -/
theorem memLp_fourierCoord (f : Scalar) : MemLp (fourierCoord f) 2 (volume : Measure X) := by
  by_cases hf : ScalarL2 f
  · rw [fourierCoord_eq_coe hf]
    exact Lp.memLp (fourierCoordL2 f hf)
  · rw [fourierCoord_eq_zero hf]
    exact MemLp.zero

/-- The Plancherel representative has the same `L²` norm as the embedded scalar field. -/
theorem eLpNorm_fourierCoord (f : Scalar) (hf : ScalarL2 f) :
    eLpNorm (fourierCoord f) 2 (volume : Measure X) =
      eLpNorm (fun x ↦ (f x : ℂ)) 2 (volume : Measure X) := by
  have hmem : MemLp (fun x ↦ (f x : ℂ)) 2 (volume : Measure X) := hf
  have hnorm := congrArg ENNReal.ofReal
    ((Lp.fourierTransformₗᵢ X ℂ).norm_map (hmem.toLp (fun x ↦ (f x : ℂ))))
  change ENNReal.ofReal ‖fourierCoordL2 f hf‖ = ENNReal.ofReal ‖hmem.toLp _‖ at hnorm
  rw [Lp.norm_def (fourierCoordL2 f hf), Lp.norm_toLp _ hmem,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (fourierCoordL2 f hf)),
    ENNReal.ofReal_toReal hmem.eLpNorm_ne_top] at hnorm
  rwa [fourierCoord_eq_coe hf]

/-- Additivity of the Plancherel representatives on the actual domain. -/
theorem fourierCoord_add {f g : Scalar} (hf : ScalarL2 f) (hg : ScalarL2 g) :
    fourierCoord (f + g) =ᵐ[(volume : Measure X)] fourierCoord f + fourierCoord g := by
  have hf' : MemLp (fun x ↦ (f x : ℂ)) 2 (volume : Measure X) := hf
  have hg' : MemLp (fun x ↦ (g x : ℂ)) 2 (volume : Measure X) := hg
  have hcast : (fun x ↦ ((f + g) x : ℂ)) =ᵐ[(volume : Measure X)]
      (fun x ↦ (f x : ℂ)) + (fun x ↦ (g x : ℂ)) :=
    Filter.Eventually.of_forall (fun x ↦ by simp only [Pi.add_apply, Complex.ofReal_add])
  have hfg : ScalarL2 (f + g) := (memLp_congr_ae hcast).mpr (hf'.add hg')
  have hLp := MemLp.toLp_congr hfg (hf'.add hg') hcast
  have hadd : fourierCoordL2 (f + g) hfg = fourierCoordL2 f hf + fourierCoordL2 g hg := by
    unfold fourierCoordL2
    rw [hLp, MemLp.toLp_add hf' hg', map_add]
  rw [fourierCoord_eq_coe hfg, fourierCoord_eq_coe hf, fourierCoord_eq_coe hg, hadd]
  exact Lp.coeFn_add (fourierCoordL2 f hf) (fourierCoordL2 g hg)

private theorem ofReal_sub_fun (f g : Scalar) :
    (fun x ↦ ((f - g) x : ℂ)) = (fun x ↦ (f x : ℂ)) - (fun x ↦ (g x : ℂ)) := by
  funext x
  exact Complex.ofReal_sub (f x) (g x)

/-- The domain of the Plancherel transform is closed under differences. -/
theorem scalarL2_sub {f g : Scalar} (hf : ScalarL2 f) (hg : ScalarL2 g) : ScalarL2 (f - g) := by
  rw [ScalarL2, ofReal_sub_fun]
  exact hf.sub hg

/-- Subtracting two `L²` fields subtracts their Fourier representatives almost everywhere. -/
theorem fourierCoord_sub {f g : Scalar} (hf : ScalarL2 f) (hg : ScalarL2 g) :
    fourierCoord (f - g) =ᵐ[(volume : Measure X)] fourierCoord f - fourierCoord g := by
  have hf' : MemLp (fun x ↦ (f x : ℂ)) 2 (volume : Measure X) := hf
  have hg' : MemLp (fun x ↦ (g x : ℂ)) 2 (volume : Measure X) := hg
  have hfg := scalarL2_sub hf hg
  have hLp := MemLp.toLp_congr hfg (hf'.sub hg') (ofReal_sub_fun f g).eventuallyEq
  have hsub : fourierCoordL2 (f - g) hfg = fourierCoordL2 f hf - fourierCoordL2 g hg := by
    unfold fourierCoordL2
    rw [hLp, MemLp.toLp_sub hf' hg', map_sub]
  rw [fourierCoord_eq_coe hfg, fourierCoord_eq_coe hf, fourierCoord_eq_coe hg, hsub]
  exact Lp.coeFn_sub (fourierCoordL2 f hf) (fourierCoordL2 g hg)

/-- Injectivity of the Plancherel transform on equivalence classes of real scalar fields. -/
theorem ae_eq_of_fourierCoord_eq {f g : Scalar} (hf : ScalarL2 f) (hg : ScalarL2 g)
    (h : fourierCoord f =ᵐ[(volume : Measure X)] fourierCoord g) :
    f =ᵐ[(volume : Measure X)] g := by
  rw [fourierCoord_eq_coe hf, fourierCoord_eq_coe hg] at h
  have hLp : hf.toLp (fun x ↦ (f x : ℂ)) = hg.toLp (fun x ↦ (g x : ℂ)) :=
    (Lp.fourierTransformₗᵢ X ℂ).injective (Lp.ext h)
  exact ((MemLp.toLp_eq_toLp_iff hf hg).mp hLp).mono fun _ hx ↦ Complex.ofReal_inj.mp hx

/-- The scalar `L²` domain is closed under sums. -/
theorem scalarL2_add {f g : Scalar} (hf : ScalarL2 f) (hg : ScalarL2 g) : ScalarL2 (f + g) := by
  have hcast : (fun x ↦ ((f + g) x : ℂ)) =ᵐ[(volume : Measure X)]
      (fun x ↦ (f x : ℂ)) + (fun x ↦ (g x : ℂ)) :=
    Filter.Eventually.of_forall (fun x ↦ by simp only [Pi.add_apply, Complex.ofReal_add])
  exact (memLp_congr_ae hcast).mpr (hf.add hg)

/-- The velocity `L²` domain is closed under sums. -/
theorem velocityL2_add {u v : Vector} (hu : VelocityL2 u) (hv : VelocityL2 v) :
    VelocityL2 (u + v) := fun i ↦ scalarL2_add (hu i) (hv i)

/-- Componentwise addition of Fourier representatives, with one common null set. -/
theorem vectorSpectrum_add {u v : Vector} (hu : VelocityL2 u) (hv : VelocityL2 v) :
    ∀ᵐ ξ ∂(volume : Measure X),
      vectorSpectrum (u + v) ξ = vectorSpectrum u ξ + vectorSpectrum v ξ := by
  have h (i : I3) : ∀ᵐ ξ ∂(volume : Measure X),
      vectorSpectrum (u + v) ξ i = (vectorSpectrum u ξ + vectorSpectrum v ξ) i :=
    fourierCoord_add (hu i) (hv i)
  filter_upwards [Filter.eventually_all.mpr h] with ξ hξ
  exact funext hξ

/-- The velocity `L²` domain is closed under differences. -/
theorem velocityL2_sub {u v : Vector} (hu : VelocityL2 u) (hv : VelocityL2 v) :
    VelocityL2 (u - v) := fun i ↦ scalarL2_sub (hu i) (hv i)

/-- Componentwise subtraction on the Fourier side, with one common null set. -/
theorem vectorSpectrum_sub {u v : Vector} (hu : VelocityL2 u) (hv : VelocityL2 v) :
    ∀ᵐ ξ ∂(volume : Measure X),
      vectorSpectrum (u - v) ξ = vectorSpectrum u ξ - vectorSpectrum v ξ := by
  have h (i : I3) : ∀ᵐ ξ ∂(volume : Measure X),
      vectorSpectrum (u - v) ξ i = (vectorSpectrum u ξ - vectorSpectrum v ξ) i :=
    fourierCoord_sub (hu i) (hv i)
  filter_upwards [Filter.eventually_all.mpr h] with ξ hξ
  exact funext hξ

/-- Equality of vector spectra implies physical equality almost everywhere in the `L²` domain. -/
theorem ae_eq_of_vectorSpectrum_eq {u v : Vector} (hu : VelocityL2 u) (hv : VelocityL2 v)
    (h : ∀ᵐ ξ ∂(volume : Measure X), vectorSpectrum u ξ = vectorSpectrum v ξ) :
    u =ᵐ[(volume : Measure X)] v := by
  have hcomp (i : I3) : ∀ᵐ x ∂(volume : Measure X), u x i = v x i :=
    ae_eq_of_fourierCoord_eq (hu i) (hv i) (h.mono fun _ hx ↦ congrFun hx i)
  filter_upwards [Filter.eventually_all.mpr hcomp] with x hx
  exact funext hx

end OldroydB
