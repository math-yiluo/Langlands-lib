# Finite test blocks in a common compact picture

Fix a spherical label and a Levi chain $M\subseteq K\subseteq N$.
`PictureBounds` assumes a common compact picture with a separable reference
space. For pairs of sections at the reference twist it asks for measurable
action coefficients and measurable local weight coefficients of polynomial
growth in the relative parameter. The sections in the coefficients are
carried back by the inverse unitary identifications. The estimates need no
choice of basis or test.

`PictureBounds.testBlock` constructs a `TestBlock` for each level test,
given a `CompactModel` and finite profiles for $M$. The proof has three steps.

1. Lift the test to a norm-one test $g$. Form the sum `twoSided` of the
   common ranges for $g$ and its adjoint test. It is finite-dimensional by
   `CommonSectionRange`, and lies in the reference sections by smoothing and
   transfer. `NormOneAdjoint` identifies the second family of operators with
   the adjoints of the first.
2. Choose a basis adapted to this subspace and pull it back at each twist.
   The finite projections fix the test action on both sides. Their selected
   basis vectors at the reference twist are sections, so the local weight
   estimates apply to all the required entries.
3. For action coefficients one needs the entire countable basis.
   `measurable_action` approximates each argument by a sequence of sections
   and uses continuity of each unitary map and of the inner product to take
   pointwise limits of measurable functions.

`testBlocks` makes these choices for every spherical term. This construction
supplies the hypotheses on finite projections used in `BlockRestriction`
for the trace integrals in Arthur, *A stable trace formula I. General
expansions*, §3, pp. 47–49, (3.14)–(3.15). The picture and its analytic
estimates remain inputs.
