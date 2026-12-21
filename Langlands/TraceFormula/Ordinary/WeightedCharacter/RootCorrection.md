# Scalar factors in the weighted limit

`RootCorrectionStatement` isolates a step in comparing the two normalizations
of weighted characters. It also treats the scalar product that occurs when
pairing a character with its contragredient. The assertion concerns scalar
families, for instance after evaluation on a matrix entry. The representation
theory needed to produce the families is separate.

## The limit

Use the Euclidean conventions of [`GMFamilies`](../../../LinearAlgebra/GMFamilies.md).
Let $R$ be a root set in a finite-dimensional real inner product space and
$a=\mathfrak a_M$ a Levi flat. Write $S$ for the positive roots of a chamber.
In `IsFamilyGerm` the functions $c_S$ agree near zero with a smooth
$(G,M)$-family on the full imaginary dual. `HasWeight` means
$$
\lim_{\Lambda\to 0}\sum_S c_S(\Lambda)\theta_S(i\Lambda)^{-1}=z
$$
through the common nonvanishing set of the denominators. The theta factors
include the inverse Gram volumes, using the Euclidean measures. This definition
also works in relative rank zero, where the denominator is $1$.

The statement asserts existence and uniqueness of $z$ and its preservation
under `correct`, which multiplies $c_S(\Lambda)$ by
$$
\prod_{\alpha\in s\cap S} g_\alpha(\Lambda(\alpha|_a)),\qquad s\subseteq R,
\quad g_\alpha(0)=1,\quad g_\alpha'(0)=0.
$$
Here $\alpha|_a$ is the orthogonal projection. A change to the coroot
coordinate and the factor $i$ can be absorbed into the function of one real
variable. Taking one ambient lift per reduced root positive for $\bar P$
selects precisely the factors that change sign from $P$ to the chamber in
question. The statement allows arbitrary subsets, including the empty set.

## Two specializations

For $f$ differentiable at zero with $f(0)\ne0$ put $d(t)=f(t)/f(0)$.
The two products allowed explicitly have individual factors
$$
  d(t)^{-1}d(t/2)^2,\qquad d(t/2)d(-t/2).
$$
The first is `halfCorrection`, Arthur's $c_\alpha$ with $f$ the rank-one
normalizing factor. The second, `pairedCorrection`, comes from applying the
half-shift prescription to two copies with a common rank-one $\mu$-function
in opposite twist coordinates. In particular the arguments are opposite
before the two values are multiplied. Both factors have derivative zero by
the product rule. The more general statement follows by inserting the roots
one at a time. The linear function $\Lambda(\alpha|_a)$ on chambers containing
$\alpha$, extended by zero to the others, satisfies wall matching. This lets
one use smooth extension for the product with that linear function and leave
a scalar divided difference tending to zero. No higher derivatives of $g$
are required. This argument concerns a regular base point. Continuation in
the representation parameter through zeros or poles is a further assertion.

## Sources

- Arthur, *Canonical normalization of weighted characters and a transfer
  conjecture*, `arthur-1998-canonical-normalization-weighted-characters`,
  SHA-256 `2e5d097a3f3eb323799d2ddfaf0ec377fe726c3d6da2d482601639abe0750b8c`,
  §2, pp. 5–7, (2.4) and the proof of Lemma 2.1, especially the formula for
  $c_\alpha$ on p. 7.
- Arthur, *On elliptic tempered characters*, `arthur-1993-elliptic-tempered-characters`,
  SHA-256 `252586bd9b5a50d81757ffb361c0d1836dabf3a421273066818dd56dab9be2c9`,
  §4, printed pp. 99 and 102, the twists following (4.3) and in (4.7).
- Arthur, *A stable trace formula III*, `arthur-stable-trace-formula-III`,
  SHA-256 `47e66b17ffa93aa45ef0be2ccedabfb250685e04521dadcef6874c8dff8e63db`,
  §6, pp. 74–76, the diagonal pair and the assertion after (6.4).
  The scalar specialization above is derived from the paired twists and
  (2.4). It does not assert the full distribution identity after (6.4).
