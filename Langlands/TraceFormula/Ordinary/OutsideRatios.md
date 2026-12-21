# Half-shift normalizing ratios on the unitary axis

J. Arthur, *A stable trace formula I. General expansions*
(`arthur-stable-trace-formula-I`, SHA-256
`16d531cfb5fec53364b51b35fa2fa63b333d768f393af9b486393261179b17cb`),
§3, pp. 42–45, uses (3.7)–(3.10) to prove Lemma 3.2. This module
implements the calculation in rank-one product coordinates. It assumes
that the factors have already been supplied in these coordinates.

## Coordinates and coefficients

Fix a reference chamber $P$. For each $\alpha\in P$, `Factors.pos`
and `Factors.neg` give the two directional factors in the **same**
real coordinate $t=\langle\operatorname{pr}_a\alpha,x\rangle$ of the
spectral parameter. Each function incorporates the imaginary unit,
the appropriate root scaling and the sign convention for its direction.
A factor grouped with others on a common restricted root line can be
assigned to one representative, using one for the redundant indices.

For a shift $v=\Lambda(\operatorname{pr}_a\alpha)$, `family` uses

$$u(t)^{-1}u(t+v/2)$$

with the positive function $u$ if the chamber contains $\alpha$ and
the negative one otherwise. This is the half shift of (3.7). On each
chosen regular domain, `Regular` requires both functions to be nonzero
and real differentiable. Under these assumptions `raw_limit` identifies
the limit in (3.8) for every Levi with `raw`, computed from the finite
first derivative formula `rootLimits`. The restriction of a chamber
to a Levi retains just its roots in the Levi subsystem. For these roots
`coord_project` proves that projecting the spectral parameter preserves
its coordinate. `subsystem_nested` shows that a further restriction
gives the same roots as direct restriction. Thus `family_limits` gives
exactly the projected values required by the splitting formula.

## Comparison and estimate

Let $r$ denote the outside factors and $s$ the local factors. Form their
pointwise product `r.mul s`. `Reciprocal` requires its two directional
functions to be reciprocal on the regular domains. On these open sets
the same identity holds for all sufficiently small shifts. Consequently
`family_mul` and `family_eq_halfShift` express the chamber product as
the global half-shift product. The fixed-parabolic comparison uses a
factor of one for roots in the chamber and the inverse of the full
positive shift ratio otherwise. Its face limits also follow from the
first derivative formula. `comparison` now supplies the hypotheses for
the analytic induction, including the local value one at the original
Levi.

`estimate_of_extensions` assumes dense open regular domains and analytic
estimates for extensions agreeing there with the local and fixed-global
coefficients. It proves agreement on the regular sets, real analyticity
and absolute integrability after a polynomial weight for the continued
outside coefficient at every Levi. `estimate` takes the estimates
directly on the two input formulas. No estimate on the outside factor
is an input. Applying this calculation to automorphic representations
requires identifying the signed factors, establishing regularity and the
global functional equation, and proving the two input estimates.
