# Orthogonality and varying constant-term exponents

Let $G$ be a connected reductive group over a number field, with a fixed
smooth dimension, a maximal split torus $T$, a generic cocharacter and
relative root reflection data. Assume restriction of real character
parameters from the minimal parabolic to $T$ is bijective. Fix a closed
matrix embedding of $G$ and a maximal compact adelic subgroup $K$ giving
Iwasawa decompositions for the minimal and all standard parabolics.
For every Siegel algebraic setup for these data, assume $K$ is compatible
with its positive torus (`IsPositiveTorusCompatible`).

In this setting fix a strictly positive direction $v$ in the real cocharacter space and
consider a sequence in the canonical $L^2$ space. The theorem
`not_orthonormal_of_holomorphicTruncations` rules out orthonormality when
the following two conditions hold for the same sequence and direction.

* `VaryingConstantTerms` gives automorphic representatives on the norm-one
  quotient with uniform bounds on the number and degrees of their
  polynomial orbits at all standard parabolics. Each form has its own
  exponent labels. For any two labels of the **same** form at the same
  proper parabolic, the exponential of the corresponding truncated
  inner-product exponent evaluated at $v$ must differ from one.
* `HasHolomorphicTruncations` gives points $z_n$ converging inside an open
  subset of a finite-dimensional complex coordinate space. At all sufficiently
  large integral multiples of $v$, the Gram matrix of the projected sequence
  has `HasHolomorphicRows` at those points. The row forms and the tuples may
  vary with the truncation.

The theorem assumes both conditions. In particular it does not assert that
all sequences of automorphic eigenforms satisfy either condition.

## Derivation

`projected_inner_eq_truncated_pairing` expresses the mixed inner product
of canonical projections as the integral of the two truncated representatives.
It uses the isometric pullback and `IsCanonicalTruncation.apply_restriction`
for each argument. The matrix entry with indices $n,j$ is linear in the
$n$-th vector.

Use `exists_truncationExhaustion` and discard enough initial terms for
both the Gram representations and `truncatedInnerProductPolyExp`. The
latter theorem gives a uniform bound on the polynomial exponentials for
all pairs. Their bases at the full group are one by
`toCharacterDual_levelProjection`. At each proper parabolic the exponent
at $v$ has the form $E(x,y)=E(x,0)+E(0,y)-E(0,0)$ by linearity of the
parameter pairing. Its exponential therefore splits into two factors,
one for each index. The finite list of possible products is indexed by
the proper parabolic and two orbit slots. The first hypothesis excludes
one for all these products on the diagonal.

By `IsTruncationExhaustion.tendsto` the projected Gram matrices converge
entrywise to the original Gram matrix. If the sequence were orthonormal,
this would be the identity matrix, contradicting `no_diagonal_polyExp_limit`.
