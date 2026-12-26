# Compact operators from continuous kernels

Let $E$ be a complex Hilbert space and $X$ a compact space with a Borel
probability measure $\mu$. Assume that $X$ or $E$ is second countable.
If $B$ is continuous from $X\times X$ to the bounded endomorphisms of $E$
in the operator norm and satisfies `HasCompactValues`, meaning that every
$B(x,y)$ is compact, then
`compact_continuousOperatorKernel` gives compactness on $L^2(X,\mu;E)$ of
$$
  v\longmapsto\left(x\longmapsto\int B(x,y)v(y)\,d\mu(y)\right).
$$
This form applies to the compact picture of parabolic induction where
compactness of the operators on the inducing space is known pointwise.

The proof derives the result from the norm continuity in `OperatorKernelEstimate`
and the Hilbert–Schmidt criterion for a continuous operator kernel. First,
`compact_family_projection` covers a compact family in operator norm by a
finite $\varepsilon/2$-net in the family. The closures of the images of the
unit ball under the finitely many centres have compact union. Take a finite
$\varepsilon/2$-net in this union and project orthogonally onto its span.
The triangle inequality and the best approximation property show that this
single projection $P$ gives $\|B-PB\|_\infty\leq\varepsilon$.

The projection factors through a finite-dimensional space and hence is
Hilbert–Schmidt. On an orthonormal basis the squared norms for the adjoint
of $PB(x,y)$ have partial sums bounded by
$\|B\|_\infty^2\sum_i\|P^*e_i\|^2$. The kernel criterion now gives a
Hilbert–Schmidt operator on the section space. Such operators are compact,
and the preimage of the compact operators under the continuous kernel map
is closed. This proves the result by uniform approximation.

`compact_integral` also handles averaging in the operator norm for any
measure. The compact operators form a closed submodule. Its isometric
inclusion commutes with the Bochner integral, including the convention of
value zero for a nonintegrable function. This lemma alone gives no
integrability assertion.
