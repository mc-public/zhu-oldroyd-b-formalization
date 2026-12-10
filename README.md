# Zhu Oldroyd–B formalization

This Lean 4 library formalizes the setting of Yi Zhu's *Global small solutions of 3D incompressible
Oldroyd-B model without damping mechanism*, J. Funct. Anal. 274 (2018), 2039–2060
([DOI](https://doi.org/10.1016/j.jfa.2017.09.002); [arXiv v2](https://arxiv.org/abs/1708.06172v2)
for the LaTeX proof source). It studies small-data evolution on the whole
space ℝ³. The velocity is viscous, but the stress equation has neither damping
nor diffusion. The coupling gives partial dissipation of the Leray-projected
stress divergence, which the paper uses in time-weighted energy estimates.

## Mathematical scope

- [Equations and classical solution predicates](<OldroydB/Model.lean>) for the
  undamped Oldroyd–B system and its Hookean elasticity application.
- [Distributional equations](<OldroydB/SobolevSolutions.lean>) and
  [Cauchy solution classes](<OldroydB/SolutionClass.lean>), including the
  initial trace and the convention of comparing the physical fields, not
  pressure representatives, when stating uniqueness.
- [Fourier norms and energies](<OldroydB/Energy.lean>) for the small-data
  condition and estimates. The data norm controls both high-frequency
  Sobolev regularity and low-frequency integrability.
- [Leray projection and commutator definitions](<OldroydB/Commutator.lean>)
  for the projected stress divergence in Proposition 3.1.

## Proved intermediate statements from the paper

The following are the four paper-facing statements with completed proofs in the
[verification inventory](<formalization.yaml>). All four are part of the
[formal library](<OldroydB.lean>) and use only propositional extensionality,
classical choice, and quotient soundness.

1. **Forward Hookean reduction (2.1)–(2.2).** On the interval $0<t\le T$ with
   $T>0$, suppose $(u,F,p)$ is a classical solution of the Hookean system. Then
   $(u,FF^{\mathsf T}-I,p)$ is a classical solution of the undamped Oldroyd–B
   system with viscosity and first coupling equal to $1$, second coupling
   equal to $2$, and objective parameter $b=-1$. The transformed stress is
   symmetric. This is a forward implication, not a reconstruction of $F$.
   [Proof](<OldroydB/HookeanClassical.lean#L278-L312>).

2. **Projected stress commutator (Proposition 3.1).** Let $u$ be continuously
   differentiable and $\tau$ twice continuously differentiable. Suppose $w$ is
   a continuously differentiable $L^2$ representative of the whole-space
   Leray projection of $\operatorname{div}\tau$, and set
   $q=\operatorname{div}\tau-w$. Define the contractions by
   $B_i=\sum_{j,k}(\partial_j u_k)(\partial_k\tau_{ij})$ and
   $K_i=\sum_k(\partial_i u_k)q_k$. Assume $\operatorname{div}\tau$ and each
   of the four fields projected in the identity below belong to $L^2$.
   Then their projected spectra satisfy the following identity almost
   everywhere in frequency:

   $$\widehat{\mathbb P\operatorname{div}(u\cdot\nabla\tau)}
     =\widehat{\mathbb P(u\cdot\nabla w)}+
      \widehat{\mathbb P B}-\widehat{\mathbb P K}.$$

   No incompressibility or stress symmetry is required, and no $L^2$
   condition is imposed on a scalar potential for $q$.
   [Proof](<OldroydB/ProjectedCommutator.lean#L17-L66>).

3. **Energy interpolation after (3.2).** For arbitrary velocity and stress
   profiles and $t\ge0$, suppose the three dissipation integrands are almost
   everywhere measurable on $[0,t]$ and both $E_0(t)$ and $E_2(t)$ are finite.
   Then $E_1(t)\le16\sqrt{E_0(t)}\sqrt{E_2(t)}$. The constant is independent
   of the profiles and the observation time, and the profiles need not
   satisfy the PDE.
   [Proof](<OldroydB/EnergyInterpolation.lean#L157-L176>).

4. **Scalar small-energy continuation step (4.2).** Let $E$ be a continuous,
   nonnegative scalar function on $[0,T]$ with $T\ge0$. Suppose $C,\delta>0$,
   $E(0)\le\delta$, and $C\sqrt{2\delta}\le1/4$. If
   $E(t)\le\delta+C E(t)^{3/2}$ throughout the interval, then
   $E(t)<2\delta$ throughout that same interval. This does not establish the
   energy inequality from the PDE or extend a solution beyond its lifespan.
   [Proof](<OldroydB/ScalarBootstrap.lean#L16-L37>).

## Proved supporting results

- **Leray projection.** The frequency multiplier is idempotent, self-adjoint
  for the Euclidean pairing, and contractive in the Euclidean norm. It fixes
  the spectrum of a divergence-free $L^2$ field with continuously
  differentiable components. It annihilates the gradient of a continuously
  differentiable scalar potential whenever the gradient belongs to $L^2$;
  the potential itself need not belong to $L^2$.
  [Multiplier](<OldroydB/LeraySymbol.lean>),
  [divergence-free fields](<OldroydB/LerayDivergence.lean>),
  [gradients](<OldroydB/LerayGradient.lean>).
- **Fourier differentiation and Sobolev estimates.** An $L^2$ weak partial
  derivative of an $L^2$ scalar field has Fourier multiplier $2\pi i\xi_j$.
  When all three weak partial derivatives belong to $L^2$, their squared
  norms sum to the integral of $(2\pi\|\xi\|)^2$ times the squared modulus of
  the field's spectrum. For $L^2$ fields with finite $H^2$ frequency norm,
  that norm controls the $L^\infty$ norm uniformly. For compactly supported
  $C^1$ real scalar functions and for real Schwartz functions, a fixed
  constant times the $L^2$ norm of the gradient controls the $L^6$ norm.
  [Derivative norms](<OldroydB/SobolevDerivativeNorms.lean>),
  [boundedness](<OldroydB/FourierSobolevEmbedding.lean>),
  [$L^6$ estimates](<OldroydB/SobolevSchwartzL6.lean>).
- **Cutoffs and low frequencies.** Cutting the spectrum to a ball defines an
  idempotent contraction on complex $L^2$; the subspace it fixes is closed and
  complete. Both the frequency cutoff and its spatial counterpart converge
  strongly to the identity as the radius grows. For $r=2\pi\|\xi\|$, the
  weight $r^{-2}$ is integrable on bounded balls and
  $[r^2(1+r^2)]^{-1}$ is integrable on the whole frequency space.
  [Cutoffs](<OldroydB/FourierTruncationCLM.lean>),
  [strong convergence](<OldroydB/FourierTruncationConvergence.lean>),
  [weights](<OldroydB/LowFrequencyWeight.lean>).
- **Pointwise equation identities.** The divergence of the strain of a
  divergence-free $C^2$ velocity is one half of its Laplacian. For a $C^3$
  velocity, the Laplacian commutes with divergence. For positive coefficients
  $\mu,\mu_1,\mu_2$, let $\gamma=\sqrt{\mu_1\mu_2}$. Evaluating a
  unit-coefficient solution at time $\gamma^2t/\mu$ and position $\gamma x/\mu$
  and multiplying its velocity, stress, and pressure by $\gamma$, $\mu_2$,
  and $\gamma^2$, respectively, gives the pointwise undamped equations with
  coefficients $\mu,\mu_1,\mu_2$. The inverse scaling gives the reverse
  implication; $b$ is unchanged in both directions. No transfer of solution
  norms or initial traces is claimed.
  [Strain](<OldroydB/StrainIdentities.lean>),
  [coefficient scaling](<OldroydB/CoefficientScaling.lean>).
- **Hookean initial algebra.** For $U=F-I$, the transformed stress is
  $U+U^{\mathsf T}+UU^{\mathsf T}$. Transposition preserves the tensor
  Fourier Sobolev norms. The squared norm of a sum of tensors is bounded by
  twice the sum of their squared norms in the same frequency weight.
  [Initial algebra](<OldroydB/HookeanInitial.lean>),
  [norm bound](<OldroydB/SpectralTriangle.lean>).

## Open statements

The [research draft](https://github.com/mc-public/zhu-oldroyd-b-formalization/tree/draft/zhu-statement-contract/Draft)
keeps the open statements for the projected strain identity, the linear
damped-wave conclusion, the two a priori energy estimates and their combined
bound (4.1), the Hookean initial-stress estimate, and the two global results.
In particular, neither the Oldroyd–B global existence and uniqueness theorem nor
the Hookean global corollary is proved. The research draft also records two
statements for editorial review of the literal pointwise-classical reading.
None of these unproved statements is a declaration on `main`.
The [mathematical contract (中文)](<blueprint/statements.zh.md>) explains how that
reading differs from the proposed energy-class formulation with persistence
of smoothness. See the [dependency blueprint](<blueprint/nodes.yaml>) and the
[kernel audit](<scripts/Audit.lean>) for the formal dependencies and checks.

For installation and contributor checks, see the
[development guide](<docs/development.md>).
