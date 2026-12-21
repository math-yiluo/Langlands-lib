# Descent for the signed inverse transpose of GL₂

`GLTwo.pinnedStatement` proves [PinnedStatement](GLTwoPinned.md) with its
five hypotheses. The argument uses the [ordinary descent theorem](GLTwoDescent.md)
with the central average, parabolic descent, diagonal descent and cutoff
hypotheses. In particular, its assertion about **every** section of the
rational Borel cosets supplies a two-variable invariance argument below.

## The adelic action

The pinning comes from `isPinned_pinnedIso` in
[PinnedBlocksProof](../../Endoscopy/Truncation/PinnedBlocksProof.md).
Over a commutative ring the formula for the inverse of an invertible
matrix is its adjugate multiplied by the inverse of its determinant.
Applying the signed reversal of `pinnedMatrix_entry` to the two-by-two
adjugate gives back the original matrix. Thus `pinnedMatrix_two` gives
$\tau(g)=\det(g)^{-1}g$ entry by entry. The comparison
`affinePointsEquiv_pinnedIso` applies this calculation to both rational
and adelic points.

The signed formula inverts scalars. Evaluating at $2I$ over $\mathbb Q$
distinguishes the automorphism from the identity, and `mem_splitCentre_iff`
identifies the canonical positive centre with positive scalar matrices.
The affine point criterion for the two-block unipotent subgroup gives
diagonal entries one and lower left entry zero. Its determinant is one,
as is the determinant of `ray u` since the two positive ideles are inverse
to each other. Both subspaces are fixed pointwise. The entry formula
preserves the lower left zero, and compatibility with coefficient extension
carries the rational matrix calculation to the principal subgroup and its
Borel, using the Borel identification in `CutoffStatement`.

For either action $\sigma$ take $D=C\cup\sigma(C)$. It is compact when $C$
is compact. A factorization $b\,a(u)k$ in `InSiegel` maps to
$\sigma(b)\,a(u)\sigma(k)$ with both outer factors in $D$ and the first
still upper triangular.

## Kernel comparison

The [twisted formulas](GLTwoTwist.md) place the character at $y$. For the
Borel, at each chosen representative $n$ of the radical quotient,
$\sigma(ny)=n\sigma(y)$. Taking the common complex scalar $\omega(y)$
out of the rational series and then out of the integral gives

$$K_{\widetilde B}(x,y)=\omega(y)K_B(x,\sigma(y)).$$

The group kernel needs only the series calculation. These manipulations
use `tsum_mul_left` and `integral_const_mul` and apply to the defining
expressions even for arbitrary tests. For the identity and trivial
character they give the ordinary signed diagonal pointwise and then at
the chosen quotient representative.

## Rational translations of the Borel kernel

Let $\Gamma$ be the principal subgroup and $B$ its rational Borel. Fix
$x$ and take $t=\mathrm{rootHeight}(x)-1$. The cutoff is one both at $x$
and at $bx$ for every $b\in B$. In the ordinary `HasSum` assertion for
$B\backslash\Gamma$, change the section only over the identity coset.
The total sum is unchanged. The lemma `fibre_eq` makes this argument for
any surjection, using `HasSum.update` and uniqueness of sums. Comparing
$1$ with $b$ gives $K_B(bx,bx)=K_B(x,x)$.

For independent variables put $w=x^{-1}y$. The test $g\mapsto f(gw)$ is
again continuous with compact support, and right translation commutes
with the left central average. Its ordinary Borel kernel at $(s,t')$ is
therefore $K_B(s,t'w)$ for the original test. The diagonal identity
applied to the translated test gives $K_B(bx,by)=K_B(x,y)$. Left
translation of the first variable alone reindexes the Borel sum at
each radical representative. Combining the two identities gives
$K_B(ax,by)=K_B(x,y)$ for arbitrary $a,b\in B$. For the group kernel
the permutation $p\mapsto a^{-1}pb$ of $\Gamma$ gives the same assertion
directly.

## Descent of the difference

The central average hypothesis applied on the compact topological support
of $f$ gives a `KernelTest` with trivial central character. For central
$z,w$ the change of variables $(x,y)\mapsto(zx,wy)$ introduces a left
factor $z^{-1}w$ in the argument of this test. Its value is unchanged.
The comparisons now give rational and central invariance of the twisted
kernel diagonals, since $\sigma$ preserves the respective subgroups and
$\omega$ is trivial on them. They give joint continuity by composition
with $(x,y)\mapsto(x,\sigma(y))$ and multiplication by the continuous
character, using joint continuity in ordinary descent.

Finally `two_terms` applies [DiagonalDescentStatement](Diagonal.md) to
the group with constant cutoff and exponent zero and the Borel with
`cutoff t` and exponent one. The group coset space is a singleton, and
rational invariance removes its chosen representative. For the Borel,
`CutoffStatement` supplies local finiteness, boundedness, measurability
and the required cutoff invariances. This gives the asserted sum for
every Borel section, local boundedness, measurability and invariance of
the difference, and its measurable descent with pointwise pullback.
Global integrability is outside the statement.
