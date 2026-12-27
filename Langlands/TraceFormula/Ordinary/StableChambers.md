# Stability of outside fixed sections under chamber normalization

In the unweighted chamber comparison of Arthur, *A stable trace formula I*,
§3, p. 48, the global operator on an outside fixed vector differs from the
normalized one by a scalar. For the half-shift normalization in
`SectionDescent`, this scalar can be cancelled as a germ at zero on almost
every relative twist. The following argument supplies this intermediate
step for the compression in `CanonicalProper`.

For each root in `Normalized.eventually_nonzero` both one-variable
factors are differentiable at zero with value one. Evaluation of a dual
parameter on the restricted root tends to zero. Continuity gives a
neighborhood where both values are nonzero. Intersecting over the finite
set of roots works for all sign choices at once, including the empty
product. In `ae_nonzero_chambers` the Haar measure in the relative
coordinates and `ae_regularSet` place the parameter in the regular set
almost everywhere. Intersecting the reference chamber with the subsystem
and applying `regular_coordinate` puts all the relevant partial ratios in
their domains. Their two half shifts thus satisfy `Normalized`.

`ChamberFactorization.ae_fixed_iff` intersects the resulting neighborhood
with the neighborhood of the chamber identity for a single outside
fixed vector. Closure of the fixed subspace under scalar multiplication,
applied also to the inverse scalar, gives the equivalence. There is no
claim that one neighborhood works for all vectors.

`ChamberFactorization.properOp` compresses the induced local weight and
the global level action to the outside fixed space. It multiplies the
compressed action by the cutoff at the ambient twist, using the full
axes and bump of the local integral.
`ae_canonicalProper` assumes that the global operators preserve the
outside fixed subspace in this sense, as well as closedness of the central
domain, compatible measures, and a splitting of the height. It transfers
preservation to the normalized operators and applies `canonicalProper`
with the matrix regularity of the factorization. For almost every relative
twist the conclusion holds for every ambient twist. This does not
establish the global preservation or chamber factorization hypotheses
for particular intertwining operators.
