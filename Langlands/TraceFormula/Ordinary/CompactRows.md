# A compactness criterion for bounded eigenrows

`CompactAveragesOn` concerns a continuous isometric adelic action $\rho$ on
a Hilbert space $E$. For each continuous compactly supported real function
$f$, integrate $\rho(g)$ against $f(g)\,dg$ with the adelic Haar measure
`Measure.haar`. Restrict the domain of this operator to $S\cap E_{\rm disc}$,
keeping $E$ as codomain. The condition asks that these maps be compact.

The argument adapts `TwistedDiscrete.FrameAverage` to actions factoring
through the norm-one projection. Let $x$ be a unit discrete level eigenrow of
absolute eigenvalue at most $L$ for the projected frame. On the frame ball of
radius $\delta$ the displacement of $x$ is bounded by $\sqrt L\,\delta$.
Indeed, the finite-level factor fixes $x$. On an archimedean flow, factoring
through the projection allows the use of `SmoothEigenrow.displacement` along
the projected flow. The isometry property bounds the displacement along a
product by the sum of the individual bounds.

`boundedRowsOn_finite_of_compactAverages` takes $S$ closed. A nonnegative
probability cutoff from `HasFrameKernels` moves every such row by at most
$1/4$ under averaging. Precompose the compact restriction with the orthogonal
projection onto $S\cap E_{\rm disc}$. The resulting compact endomorphism
sends each of the indicated rows in $S$ to a vector of norm at least $3/4$.
By `finite_of_isCompactOperator_orthonormal` any orthonormal family of those
rows is finite, which gives the conclusion by `boundedRowsOn_finite`.

For a spanning frame, `hasFrameKernels_of_span` gives these cutoffs at each
compact open finite level. Apply the argument to the orthogonal complement of
the cuspidal space in the canonical action and to the whole space of each
source action in the regular Weyl sum. Triviality on the split directions is
`canonical_action_projection` and `normOneInduced_projection`, respectively.
`DiscreteComponent.finiteProfiles_of_compactAverages` combines these two
implications via `ProperRows`, assuming the two compactness conditions, an
adapted frame and the radius Casimir identity.
