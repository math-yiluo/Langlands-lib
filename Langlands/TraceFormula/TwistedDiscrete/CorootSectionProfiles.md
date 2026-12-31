# Scalar profiles of coroot sections in the inducing space

`corootSection` evaluates the normalized height section at the image of a
relative coroot coordinate $b$. For any function $\psi$ and any adelic point
$g$, the resulting function of $b$ belongs to `relativeHeightModes` of $\psi$.
Indeed, take the positive split point $x$ with logarithm $-H_P(g)$. In the
height section formula one may use the product of the relative split point
at $b$ and $x$. The normalizing character at $x$ is constant in $b$, and the
remaining factor is the square root of the relative coordinate density. This
gives a generating profile at the new base point $\pi(x)g$ times a scalar.

`profile_of_linear` transfers such pointwise membership in a finite-dimensional
function space to the image of the family under any complex linear functional.
The finite interpolation formula uses the same nodes and weights at every
adelic point, so it is an identity of functions before applying the functional.

For an untwisted realized action, `exists_section_maps` takes linear left
inverses of the inclusion of forms and of their injective evaluation map.
The resulting linear maps in the two directions agree with the graph of
continuous sections. No continuity of the extensions is asserted.
`corootSection_linear_profile` applies interpolation to the composite with
the map from functions to Hilbert vectors. Thus every linear functional of
the inducing vectors, in particular every inner product with a fixed vector
in the first slot, has its profile in the same relative height space when
that space is finite-dimensional. These are internal consequences of the
height normalization and the section model.
