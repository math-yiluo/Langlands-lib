# The constant term for split `GL₂` and its diagonal Levi subgroup

This module states the explicit check of the normalized constant term of the modules
`Langlands.TraceFormula.Local.ConstantTerm.Basic` and `Ordinary` for `G = GL₂(F)`, the diagonal
Levi subgroup `M = GL₁ × GL₁` and the upper triangular Borel subgroup, over a locally compact,
second countable, Hausdorff topological field `F`. The existence of an Iwasawa chart is asserted
when `F` is not discrete, that is, when `F` is a local field; the computations hold for every
chart, over every such field. The absolute value is
`|c| = distribHaarChar F c` (Mathlib, `MeasureTheory.Measure.Haar.DistribChar`): the factor by
which `x ↦ c x` multiplies an additive Haar measure of `F`, so that `μ(c E) = |c| μ(E)`. This is
the normalized absolute value of a local field.

## Definitions

- The instances `locallyCompactSpaceMatrix`, `secondCountableMatrix`, `secondCountableMatrixOp`
  and `secondCountableGL` provide local compactness and second countability for
  `Matrix (Fin 2) (Fin 2) F` and `GL (Fin 2) F` (Mathlib gives local compactness of the units
  through the closed embedding `Units.embedProduct`, and second countability follows from that
  embedding).
- `diag F : Fˣ × Fˣ →ₜ* GL (Fin 2) F`, `(a, b) ↦ diag(a, b)`.
- `upper F`, the subgroup of matrices `[[1, x], [0, 1]]`, described by the entries
  `g₀₀ = 1`, `g₁₀ = 0`, `g₁₁ = 1`.
- `unipotent F x = [[1, x], [0, 1]]`, and `coordinate F I hU : F → I.U` the same map into the
  radical of an Iwasawa chart `I` whose radical `I.U` equals `upper F`.

## The statement `GLTwoStatement`

The module states the check and does not prove it. Write `t = diag(a, b)`.

1. If `F` is not discrete, there is an Iwasawa chart `I : IwasawaChart (GL (Fin 2) F) (Fˣ × Fˣ)`
   with `I.i = diag F` and `I.U = upper F`. A nondiscrete locally compact Hausdorff field is `ℝ`,
   `ℂ` or a nonarchimedean local field; then `K` can be taken to be `O(2)`, `U(2)` or `GL₂(𝒪)`,
   and `GL₂(F) = B K` is the Iwasawa decomposition. The hypothesis is needed: for an infinite
   discrete field such as `ℚ`, `GL₂(F)` is discrete, so a compact subgroup `K` is finite, while
   `G = i(M) U K` would make `K` map onto the infinite set `B(F)\GL₂(F) ≅ ℙ¹(F)`.

2. For every such chart, whatever its compact subgroup `K`, the modulus of the untwisted Levi chart
   `I.ordinaryChart` at `t` is `|a / b|`. Indeed `t [[1, x], [0, 1]] t⁻¹ = [[1, a x / b], [0, 1]]`,
   so conjugation by `t` on `U ≅ F` is multiplication by `a / b`, which multiplies Haar measures
   by `|a / b|`: this is `δ_B(t)`.

3. For `a ≠ b`, the commutator map of `Basic` at `t` is
   `[[1, x], [0, 1]] ↦ t⁻¹ [[1, -x], [0, 1]] t [[1, x], [0, 1]] = [[1, (1 - b / a) x], [0, 1]]`, so
   `LeviChart.Jacobian t |1 - b / a|` holds (the torus is commutative, so conjugating `t` by `M`
   changes nothing). Moreover
   `δ_B(t)^{1/2} |1 - b / a| = |a - b| / |a b|^{1/2} = |(a - b)² / (a b)|^{1/2}`, which is
   `|D^G(t)|^{1/2}`, with `D^G(t) = (1 - a / b)(1 - b / a) = -(a - b)² / (a b)` the Weyl
   discriminant and `D^M(t) = 1`.
   So the normalizing factors of `ConstantTermOrbitalStatement` are `d_M = 1` and
   `d_G = |D^G(t)|^{1/2}`. Under the remaining hypotheses of `Basic`, including integrability of
   the ambient weighted orbit for the chosen quotient measure, the identity at `t` reads
   `I^M(t, ω ∘ i, f_{M,ω}) = |D^G(t)|^{1/2} I^G(t, ω, f)`. This is the identity
   `I^{M̃}(γ, ω, f_{M̃,ω}) = I^{G̃}(γ, ω, f)` of Mœglin–Waldspurger, vol. 1, §I.3.1, p. 56, for
   orbital integrals normalized by `|D|^{1/2}`.

4. Let `dx` be an additive Haar measure on `F` and `dk` a Haar measure on `K`, such that the image
   of `dx` under `x ↦ [[1, x], [0, 1]]`, times `dk`, satisfies the Iwasawa integration formula for
   `dg` and `dm`. Then, for every character `ω` and function `f` on `GL₂(F)`,
   `f_{M,ω}(t) = |a / b|^{1/2} ∫_{F × K} ω(k) f(k⁻¹ t [[1, x], [0, 1]] k) dx dk`. This is the
   definition of `LeviChart.constantTerm` with the measure on `U × K` identified through the
   uniqueness clause of `IwasawaMeasureStatement`, the coordinate `x ↦ [[1, x], [0, 1]]` and
   item 2.

The same example shows why the formula printed on p. 56 of Mœglin–Waldspurger, which conjugates by
`uk` and has no factor `δ_P^{1/2}`, cannot be the definition: for `F` nonarchimedean,
`K = GL₂(𝒪)`, `ω = 1`, `t = 1` and `f = 1_K`, its integrand `f(k⁻¹ u⁻¹ u k)` is `1` on all of
`U × K`, of infinite measure; item 4 gives `vol(𝒪, dx) · vol(K, dk)` instead.
