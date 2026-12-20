# Transport of square-integrable inducing forms

Let $P=MU$ and $Q=NV$ be presented by `InducingParabolic` data $X,Y$ for a
connected reductive group $G$ over a number field. Let $\tau$ be an
$F$-automorphism of $G$. Assume the restriction of $\tau^{-1}$ from $Q$ to
$P$ is given by an isomorphism respecting the specified Levi and radical
embeddings via isomorphisms $N\simeq M$ and $V\simeq U$. The target compact
is the inverse image of the source compact under $\tau^{-1}$. The two
matrix realizations and differential data may differ.

For every continuous circle character $\chi$ of the ambient adelic group
trivial on $A_G G(F)$, `InducingFormPullbackStatement` asserts
\[
 v\in A^2_P \quad\Longleftrightarrow\quad
 (\chi v)\circ\tau^{-1}\in A^2_Q.
\]
Here $A^2_P$ means `X.IsForm`, defined by `IsSquareIntegrableInducedForm`.
This includes smoothness, finiteness under the infinite compact and the
centre of the enveloping algebra, moderate growth, the left transformation
conditions, and square integrability on the specified compact times the
canonical quotient of the Levi. The statement concerns functions before
completion, and makes no claim about a common compact under arbitrary
translations.

## Origin and the zero shift

This is the inducing-form comparison for `RelativePacketPullbackStatement`
at $\nu=0$. The important restriction is that $\chi$ is an **ambient**
character. On the Levi split component the expected triviality follows by
taking the Weyl norm of a positive $|W|$-th root in a maximal split torus.
The norm is in the positive central split component by the centrality
argument of `GroupScheme.Rational.WeylTorusNorm`, and every factor has
the same character value by conjugation. Thus no additional shift is
needed in this application. The same conclusion does not follow for an
arbitrary character given only on $M(\mathbb A)$.

The other ingredients are transport of the radical and rational Levi
invariances, triviality of ambient characters on the unipotent radical,
and functoriality of the modulus. The compact probability measures
correspond, and the two canonical Levi quotient measures correspond up to
a positive scalar as in `map_canonicalMeasure`. This suffices for the
integrability condition. The analytic comparison also needs smoothness of
the character on infinite points, a finite open level, and polynomial
comparison of the two adelic norms. For centre finiteness the change of
variables acts through the enveloping algebra map of the differential,
combined with the character shift in `exists_centerShift_plotSmoothMultiplication`.
One must transport a single ideal of finite codimension valid for every
finite slice.
