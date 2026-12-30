# Ordinary character expansions on the adelic Hecke spaces

This module proves the two adelic character expansions of Arthur, *A stable trace formula I. General expansions*, §3, pp. 39–40, (3.5)–(3.6), in the norm-one and projected models of the test spaces from §§1–2, pp. 13–14 and 24–25. Each irreducible is tagged by its connected component. Representations with the prescribed character are indexed by their restrictions to the norm-one group, with the character condition imposed on the norm-one part of the central torus. The sum over components uses the K-group convention of §4.

Fix a discrete system $D$ satisfying `IsStandardAtInfinity`. In particular `DiscreteInput.standard` verifies these hypotheses for the system obtained from the group, central character, measures and geometric coordinates. All formulas hold at every real radius $t$, including $t=0$.

## Before central projection

`normOneTrace` is the sum of the fixed-radius traces on a tuple $g$ of norm-one Hecke tests. The support `NormOneSupport` consists of the classes at radius $t$ with nonzero `aDisc`, without imposing a central character. `normOne_expansion` proves

$$
I_{t,\mathrm{disc}}(g)
  = \sum_{\pi\in\Pi_{t,\mathrm{disc}}(G)}
    a_{\mathrm{disc}}^G(\pi)\operatorname{tr}\pi(g).
$$

`traceable_normOne` gives traceability on this support. The proof applies `TraceFamily.expansion_support` using the estimates from `DiscreteConvergence`. Absolute summability on each component and finiteness of the index set give a `HasSum` on the disjoint union. Linearity of the integrated character on traceable tests and uniqueness of this sum give `normOneDistribution`.

## With central character

`adelicDistribution` uses `AdelicDiscrete.distribution` on the full space of projected Hecke tuples. The starting level supplies a cofinal family for linearity. `adelicDistribution_eq` shows independence of that level, and `adelic_extend` gives `discreteAt` on extension by the prescribed outside units at any level.

`adelic_expansion` gives the same character sum on `D.Support t`, imposing the prescribed character on each component. `adelic_expansion_all` extends it by zero to `D.Fibre t`. Both series have unconditional sums in $\mathbb C$, hence converge absolutely. For the first, `AdelicDiscrete.eventually_range` realizes any projected tuple at a sufficiently large level, where `IsStandardAtInfinity.expansion` applies. The second uses the full-fibre expansion of `AdelicDiscrete` with the estimates supplied at every level.

For the system from `DiscreteInput`, `translate` translates every component by the same norm-one torus element through its central embedding. Given any lift $g$ of $f$, `adelic_projection` proves

$$
 I^\zeta_{t,\mathrm{disc}}(f)
   = \int_{Z(F)\backslash Z(\mathbb A)^1}
        I_{t,\mathrm{disc}}(g_z)\,\zeta(z)\,dz,
 \qquad g_z(x)=g(zx).
$$

The quotient measure is the invariant probability. `adelic_integral` uses a level presentation of $f$ and `distribution_integral` with the given lift. `sum_integrand` identifies the sum of the component integrands, and `integrable_normOneDistribution` gives integrability by the finite sum rule. This proves independence of the lift through the equality with the same projected linear form. Finally `adelic_normalized` applies `distribution_normalized` at a refinement presenting $f$, with the given lift and any allowed tuple of height profiles. This uses the split Haar measures from the input coordinates.
