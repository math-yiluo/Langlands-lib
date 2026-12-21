# Regular images of complex matrix groups

The matrix quotient in `TwistedBarred` requires an algebraic image and
regular matrix entries. This module proves a general fact used to pass
from the entries to algebraicity of the image. `Algebraic.range` says that
if $G\subset\mathrm{GL}_n(\mathbb C)$ is algebraic and
$f:G\to\mathrm{GL}_m(\mathbb C)$ is a group homomorphism whose entries are
`MatrixRegular`, then its range is algebraic in the sense of `SigmaData`.

## Constructibility on complex points

A subset of $\mathrm{GL}_m(\mathbb C)$ is `MatrixConstructible` if it is
the inverse image of a constructible subset of the prime spectrum of
$\mathbb C[X_{ij}]$ under the map taking a matrix to the maximal ideal
of its entries. Here only the entries of the matrix are used.

In the source use both sets of entries from `matrixLocus`. By
`Algebraic.locus`, its complex points are exactly the common zeros of
its vanishing ideal. Choose polynomials for the entries of $f$, giving
a substitution from the target polynomial ring to the source polynomial
ring. This ring map is of finite type over a Noetherian ring, hence of
finite presentation. Chevalley's theorem in Mathlib,
`PrimeSpectrum.isConstructible_comap_image`, makes the image of the
closed source locus constructible in the target spectrum.

To see what this gives on complex points, let the ideal of a target point
be the contraction of a prime in the source locus. Extend this prime to a
maximal ideal, which comes from a complex point by the Nullstellensatz.
It is still in the source locus. The coordinate equations for the given
target point still vanish, giving exactly the desired preimage. Conversely
a preimage point gives such a prime by evaluation. This proves
`Algebraic.constructible_range`.

## From constructibility to algebraicity

For a constructible set in the spectrum and a nonempty set $A$ of complex
points, there is a polynomial $p$ with $A\cap D(p)$ nonempty on which
membership is constant. The proof uses induction by open sets, unions and
complements. In the open case one uses a basic open at a point of the
intersection if there is one. For a union one restricts successively and
multiplies the two polynomials.

Suppose $G$ is a constructible subgroup and $x$ satisfies all its polynomial
equations. Let $I(y)$ be the ideal of entries of $yG$. Then
$I(y)\subseteq I(yx)$ by evaluating $t\mapsto p(ytz)$ at $x$ for every
$z\in G$ and $p\in I(y)$. Choose $y$ with $I(y)$ maximal among these
ideals by Noetherianity. The inclusion is then an equality, and translating
by $y^{-1}$ gives $I(1)=I(x)$. Apply the preceding paragraph to the entries
of $G\cup xG$. The relatively basic open obtained meets both cosets since
they have equal ideals. Membership in $G$ is constant on that open, so
$xw\in G$ for some $w\in G$. Thus $x\in G$, proving
`MatrixConstructible.algebraic` and completing the argument.
