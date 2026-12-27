# The commutant of semistandard discrete-series induction

Let $G$ be connected reductive over a nonarchimedean local field. Fix a
maximal split torus, a generic cocharacter, and a compact open subgroup
$K$ satisfying `IsSpecialVertexCompact` and the minimal Iwasawa
decomposition. Choose a split component in each semistandard Levi
model. On its quotient use the Borel Haar measure assigning mass one
to the image of the compact trace. The compact pictures at $K$ are
`CompactData.atMinimalIwasawa`. The modular character normalization is
`rationalSemistandardModularNormalization`.

`RGroup.WeylCommutantStatement` asserts existence of Weyl section
comparison data for these choices. For any such data and any index $t$
consisting of a parabolic and a unitary twist orbit of discrete series,
there is a section of the compact Weyl lifts with the following
properties for every inducing representative $A$ in that orbit.

* The normalized induction $E$ is nonzero and $A$ is unitarizable.
* The stabilizing Weyl classes form a group $W$ under multiplication
  represented by rational normalizer elements.
* For each positive invariant form on $A$, the associated compact form
  on $E$ gives a norm for which $W$ acts by norm-preserving projective
  operators $U_w$. Each operator is a self-intertwining equivalence,
  and its tensor action in Fourier coordinates equals the comparison
  followed by transport back to $A$.
* A complex-linear endomorphism of $E$ commutes with every rational
  point of $G$ exactly when it lies in the complex span of the $U_w$.

This is a statement about the smooth algebraic commutant. It gives
spanning and leaves linear independence after taking the scalar
quotient as a separate issue.

The internal construction combines `WeylStabilizerGroupStatement` and
`WeylStabilizerActionStatement` with the Schwartz realization in
`WeylImageStatement` and the algebraic criterion `WeylSpanStatement`.
The special compact supplies the comparisons and the packet data.
The use of actual packets rests on `rationalSourceComponentContinuity`,
`temperedInductionAt` and square integrability of the spherical weight
from `rationalXiUpperBound`. These analytic facts enter the construction,
so the hypotheses require only the specified group and geometric data.
