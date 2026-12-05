# Integrals over a coset space that vanish along a normalized subgroup

The module `Langlands.TraceFormula.LeftQuotientUnipotentVanishing` proves
`integral_leftQuotient_eq_zero_of_unipotent`. It is the argument of the Library theorem
`twistedOrbitalIntegral_eq_zero_of_integrable_unipotent` (module
`Langlands.TraceFormula.IntegrableUnipotentOrbitalVanishing`), applied to an arbitrary
integrable function on the coset space rather than to the pullback of an orbital integrand.

## Statement

Let `G` be a locally compact, second countable Hausdorff topological group with its Borel
σ-algebra. Let `H` be a closed subgroup, and write `H \ G` for its space of cosets `H x`
(the Library's `LeftQuotient H`, with `leftQuotientMap H : G → H \ G`). Assume:

- `μ_G` is a left and right invariant Haar measure on `G`, and `μ_H` is a right invariant
  measure on `H`, finite on compacts and positive on open sets;
- `ν` is a measure on `H \ G` compatible with `μ_G` and `μ_H` (`IsCompatible`);
- `K` is a compact open subgroup of `G`;
- `U` is a closed subgroup with a left and right invariant Haar measure `μ_U`, normalized by
  `H` (`t u t⁻¹ ∈ U` for `t ∈ H`, `u ∈ U`);
- for every compact `C ⊆ G` there is a compact `D ⊆ G` containing every `t ∈ H` that lies in
  `U C`.

Let `F : H \ G → ℂ` be `ν`-integrable, with `x ↦ F(H x)` measurable, and suppose that
`∫_U F(H u x) dμ_U(u) = 0` for every `x ∈ G`. Then `∫_{H\G} F dν = 0`.

## Proof

Let `W_j = C_j K`, where `(C_j)` is Mathlib's `compactCovering` of `G`. Each `W_j` is compact
and open and is invariant under right multiplication by `K`. Let `α_j` be the cutoff
`cosetCutoff H U μ_H W_j` of the Library module `Langlands.TraceFormula.UnipotentOrbitalVanishing`.
It is the indicator of `U W_j` times the inverse of the `μ_H`-mass of `{t ∈ H : t x ∈ U W_j}`.
It is continuous (`continuous_cosetCutoff`), and invariant under left multiplication by `U`
because `H` normalizes `U` (`cosetCutoff_subgroup_mul`).

1. *Integrability.* Put `a_j(x) = α_j(x) F(H x)`. By the Weil formula for `ν`, the integral
   of `‖a_j‖` over `G` is the integral over `H \ G` of `‖F‖` times the `H`-average of
   `‖α_j‖`, and that average is at most `1` (a private lemma, as in the orbital module). So
   `a_j` is integrable on `G`.
2. *Vanishing on `G`.* For `u ∈ U`, `a_j(u x) = α_j(x) F(H u x)`, so `∫_U a_j(u x) du = 0` by
   hypothesis. Integrating over `U \ G` with a compatible measure (the Library's
   `integral_integral_out_eq`) gives `∫_G a_j dμ_G = 0`.
3. *Back to the quotient.* Since `F(H t x) = F(H x)` for `t ∈ H`, the `H`-average of `a_j` at `x`
   is `F(H x)` times the `H`-average of `α_j`. That average is `1` if some `t ∈ H` has
   `t x ∈ U W_j` (`integral_cosetCutoff_of_exists`, which uses the compactness hypothesis on
   `H ∩ U C`) and `0` otherwise (`integral_cosetCutoff_of_not_exists`). So it is the
   indicator of the open set `S_j = H \ (U W_j)` in `H \ G`, and the Weil formula gives
   `∫_{S_j} F dν = ∫_G a_j dμ_G = 0`.
4. *Exhaustion.* The sets `S_j` increase with `j` and cover `H \ G`, since every coset meets
   some `C_j`. By dominated convergence (Mathlib's `tendsto_setIntegral_of_monotone`) the
   integrals over `S_j` tend to `∫_{H\G} F dν`, which is therefore `0`.

## Use

The module `Langlands.BaseChange.TwoBlockLeftQuotientVanishing` applies this with `H` the
centralizer of a regular element of a two-block Levi subgroup of `GL_n(F)` and `U` the
unipotent radical of the corresponding standard parabolic subgroup. The result is the
vanishing of orbital integrals off the elliptic set, for integrands that need not come from a
Schwartz–Bruhat function.
