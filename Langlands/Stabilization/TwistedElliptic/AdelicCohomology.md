# Adelic cohomology and the obstruction group

Let \(F\) be a number field and \(\Gamma=\operatorname{Gal}(\bar F/F)\)
with its Krull topology. Following Labesse, *Cohomologie, stabilisation et
changement de base*, §§1.4 and 1.8, and *Stable twisted trace formula*,
IV.1–2, put
\[
 \overline{\mathbb A}_F=\bar F\otimes_F\mathbb A_F .
\]
This expresses the algebra obtained by taking the direct limit of the
adeles of finite extensions of \(F\). The function `Adelic.sigma` acts
by \(\sigma\otimes 1\) on this algebra.

## Coefficients

For a torus \(U\), `Adelic.action` is the corresponding action on the
group of scheme points \(U(\overline{\mathbb A}_F)\).
`Adelic.Classes` is the quotient by the image of \(U(\bar F)\) under
extension along the first tensor factor. The action descends since this
extension is equivariant. Extension from \(U(\mathbb A_F)\) along the
second factor takes values in the invariants.

`ThreeTori.adelic` and `ThreeTori.classes` apply these constructions
term by term to the actual complex of tori. Postcomposition with a torus
homomorphism commutes with extension of coefficients by associativity
of composition on schemes. This gives the equivariant differentials,
the projection between complexes, and the edge maps from adelic points
of the last torus. The groups `CoeffComplex.H0` use locally constant
Galois cochains for the discrete coefficient topologies.

`AdelicCoefficientStatement` asserts that the orbit maps are locally
constant in all terms, also for the ambient complex below. It is stated
without proof. Its mathematical basis is that a point of a finite type
affine torus over the tensor product uses only finitely many elements
of \(\bar F\), fixed by a common open subgroup of \(\Gamma\).

## The map to adelic classes

Fix a `TorusResolution` of \(i:I\to G\). In the model
\([S_{\rm sc}\to T_{\rm sc}\to V]\) with \(V=T/S\), `AdelicH0` and
`ClassH0` compute respectively
\[
 H^0_{\rm ab}(\mathbb A_F,I\backslash G),\qquad
 H^0_{\rm ab}(\mathbb A_F/F,I\backslash G).
\]
The quotient torus has already been formed when taking points, as
explained in `TorusResolution`. `AmbientH0` uses the adelic points of
\([1\to T_{\rm sc}\to T]\) in the same degrees \(-2,-1,0\).
The map `fromAmbient` is trivial in degree \(-2\), the identity in
degree \(-1\), and \(T\to V\) in degree zero. Composing on cohomology
with projection to adelic classes gives `ambientToClasses`.
Thus `E` is the abelian cokernel
\[
 \operatorname{coker}\left[
 H^0_{\rm ab}(\mathbb A_F,G)\longrightarrow
 H^0_{\rm ab}(\mathbb A_F/F,I\backslash G)\right]
\]
of IV.1, p. 510, and IV.2, p. 514. The domain uses adelic coefficients
throughout. The constructions are indexed by the chosen resolution.
This module makes no comparison of different resolutions.
