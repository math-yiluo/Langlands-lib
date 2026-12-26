# Tests and stable indices for the global Levi forms

Arthur, *A stable trace formula I. General expansions*, §1 p. 23,
uses $\mathcal H(G^Z_V,\zeta_V)$ in the global problem. `GlobalTests J T`
realizes this as the space `T.space` of a `GeometricTests` on the central
height domain. `J` supplies the levels and orbital measures on the full
product. Its admissibility includes every infinite place. `good` and
`integral` impose the unramified choices for the character, groups, levels
and measures away from $V$.

The restriction map and its surjectivity are analytic input. The product
condition prescribes its value on generators. `blockValue` evaluates the
joint infinite test on all its components and multiplies with the finite
place values in the formula for restriction. Thus the presentation allows
smooth functions jointly in the archimedean variables. Decomposability
across individual infinite places as in §9 p. 115 needs further analysis
when applying splitting formulas. `GlobalTests.extend` chooses a linear
right inverse using surjectivity over $\mathbb C$.

For a relevant induced datum, `InducedDatum.Transfer` takes as input the
hypotheses for the transfer graph of `TransferData`, with exceptional set
inside $V$. `relevel` identifies the source tests at the level of all the
specified ordinary orbital integrals. On the target, restriction on the
auxiliary group has a product formula on generators evaluated on the
designated tuple `fun v => A.setup.aux.localIndex v.val`. Surjectivity
of `restrict` is a separate hypothesis (`onto`). The subspace of stably
null tests and descent of restriction to the stable orbital quotient are
inputs.
The equation `commute` says that restricting a representative gives its
prescribed stable class. `Transfer.toStable` composes the source change,
ordinary quotient map, canonical `transferAt` and this descent. This gives a
map on extended tests, before any assertion of independence of extension.
See §§4–5 on transfer and §9 pp. 114–115 on the canonical normalization.

`StableIndices` supplies the two auxiliary domains on the same tests.
`DistributionBasis.Δ` gives the stable part of the endoscopic geometric
basis on p. 114. For §5 pp. 76–77 and §9 p. 128, `SpectralBasis` takes as
input the space of generalized characters as linear forms and its
irreducible and endoscopic bases. `SpectralBasis.Φ` selects exactly those
endoscopic vectors killing the stably null tests. `stableSpan` asserts
that these span the stable part. These are the basis inputs to the two
formulas. There is no construction of characters or packets here.
