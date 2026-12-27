# A finiteness criterion from two limits of truncated norms

For orthogonal projections $P_n$ onto complete subspaces $S_n$ and a unit
vector $x$, `truncationDefect S x` is the sequence
$1-\|P_n x\|^2$, the squared norm removed by projection.

`finite_eigenfamily_of_truncationDefect` considers an orthonormal family of
canonical discrete eigenrows at one compact open level and one bounded
spectral window. Suppose the frame has probability kernels, each $S_n$
has `HasBoundedProjectedTests`, and the projections converge strongly to
the identity. The theorem gives finiteness of the family if its defect
sequences have finite-dimensional real span. The projection hypotheses
hold in particular for `IsTruncationExhaustion` with a generic cocharacter.

## Why columns of the defect matrix tend to one

`exists_smooth_window_approximation` derives a uniform approximation by a
smooth adelic test. Choose a probability kernel on a small frame ball. The
open set where this kernel is nonzero contains a point $a$. On translating
this set on the left by $a^{-1}$ one obtains a neighbourhood of the identity.
If $g$ belongs to that neighbourhood, unitarity bounds the displacement at
$g$ by the sum of the displacements at $a$ and $ag$. The frame estimate
bounds each summand by half the desired error. Integration against a smooth
probability test supported in this neighbourhood gives the approximation.

For a fixed $n$, `HasBoundedProjectedTests.isHilbertSchmidt` makes the
composition of this smooth test with $P_n$ compact. On an orthonormal family
only finitely many images can exceed any positive norm threshold. As $P_n$
is contractive and the approximation error can be arbitrarily small,
`tendsto_projected_eigenfamily` gives convergence of the projected norms to
zero along the cofinite filter on the index set. Thus the defects in a fixed
column tend to one.

## Why rows tend to zero

Strong convergence of $P_n$ gives convergence of each row of defects to zero.
`finite_of_two_limits` rules out an infinite family under the span hypothesis.
Indeed a finite-dimensional span is closed for the product topology on
$\mathbb R^{\mathbb N}$. For an infinite index set the cofinite filter is
nontrivial, so the column limits put the constant sequence one in this span.
Every finite linear combination of rows tends to zero, a contradiction.
This argument needs no quantitative rate for either limit.
