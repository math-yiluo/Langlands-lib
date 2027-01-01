# Cohomology of a shifted pair

Let $D$ be a `CoeffComplex` with trivial last group. Write $A,B$ for
the first two coefficient groups and $f:A\to B$ for the differential.
We use locally constant cochains as in [TotalZero](TotalZero.md).
Placing $f$ in degrees $-1$ and $-2$ separately gives the cochain maps
`firstOnOne` and `firstOnTwo`. Write $f_i$ for their maps on classes.

## Order comparison

The maps of [ConeFiniteness](ConeFiniteness.md) fit into the sequence

$$
 H^1(A)\xrightarrow{f_1} H^1(B)
 \longrightarrow H^0(D) \longrightarrow H^2(A)
 \xrightarrow{f_2} H^2(B).
$$

The three kernel identities establish exactness at the interior terms.

* A cocycle in $B$ that becomes a total boundary is $f(u)\,\partial v$
  where $\partial u=1$. Its class is $f_1[u]$. Conversely $f(u)$ is the
  middle component of the boundary of $(u,1)$ for every cocycle $u$.
* The projection kills cycles coming from $B$. The converse follows
  from `ker_toDegreeTwo_le`, which removes a coboundary in $A$.
* If $f(a)=\partial u$, then $(a,u,1)$ is a total cycle projecting to
  $a$. Conversely the middle component of a total cycle supplies such
  a cochain $u$.

Applying the kernel and range cardinality formula to the first three
arrows, `pair_card` gives

$$
 |H^1(A)|\,|H^0(D)|=|\ker f_1|\,|H^1(B)|\,|\ker f_2|.
$$

This identity uses `Nat.card` throughout and requires no cancellation.

## The first kernel

For `first_kernel_card` assume $f$ injective and the actions discrete in
the sense of `DiscreteAction`. The last group of $D$ is now unrestricted.
Let $M\subset B$ consist of elements with invariant image modulo $f(A)$
and $I\subset M$ of elements whose coset contains an invariant lift.
The homomorphism from $M$ to $H^1(A)$ sends $b$ to the class of the
unique cochain $u_b$ with

$$
 f(u_b(\sigma))=\sigma b/b.
$$

Injectivity of $f$ gives local constancy, the cocycle equation and
multiplicativity. The image is precisely $\ker f_1$ since the image of
a cocycle represents zero exactly when it is a coboundary in $B$.
The equation $u_b=\partial a$ is equivalent to invariance of $b/f(a)$.
Thus the kernel is $I$, giving $|\ker f_1|=[M:I]$. This form of the
connecting map allows the index on fixed classes to be computed using
any surjective realization of the cokernel.
