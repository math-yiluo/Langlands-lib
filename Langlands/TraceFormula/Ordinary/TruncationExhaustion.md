# Strong convergence along an Arthur truncation ray

Fix the data for the canonical Arthur truncation, including a generic
cocharacter, an Iwasawa compact subgroup and the bijective restriction to
the maximal split torus. Let $v$ be strictly positive on the simple roots.
`IsTruncationExhaustion` consists of positivity of the direction, increasing
closed subspaces $S_n$ of the canonical automorphic $L^2$ space, and two
properties at each $n\in\mathbb N$. Orthogonal projection onto $S_n$ realizes
Arthur truncation at $(n+N)v$ on bounded-on-compacts measurable representatives
on the norm-one quotient. Every smooth compact test applied to any vector
becomes essentially bounded after that projection.

`exists_truncationExhaustion` chooses $N$ and the spaces for any such $v$.
It uses `exists_arthurProjectionRay` and
`exists_boundedProjectedTests_of_truncation`. The finitely many simple root
values eventually exceed the thresholds of both results. The integer samples
of the ray based at $Nv$ are increasing by `IsArthurProjectionRay.mono`.

`IsTruncationExhaustion.tendsto` proves that the projections converge strongly
to the identity. Monotonicity first gives convergence to projection onto the
closure of the union. To identify this last projection it suffices by $L^2$
induction to show that it fixes constant multiples of indicators of finite
measure sets. Pull such a vector back to the norm-one quotient. Its measurable
representative lifts to a bounded rational-invariant function by extending by
zero outside the norm-one group. `truncationRay` with `truncationFiniteness`
gives eventual equality to that representative at each point. The countably
many projected representatives agree with the truncations off one null set.
On the other hand, norm convergence after pullback gives a subsequence
converging almost everywhere to the pullback of the limiting projection.
Uniqueness of this limit and injectivity of pullback finish the argument.
No pointwise uniformity of the truncation threshold is required.
