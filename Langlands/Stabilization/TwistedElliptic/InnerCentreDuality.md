# Global dualities in the coordinates of an inner form

`InnerCentreDualityStatement` states the two arithmetic identifications used
in [TamagawaComparison](TamagawaComparison.md). They compare the cohomological
terms in Labesse (2001), Theorem 3.5 and Corollary 3.6, p. 425, with the
terms in [the dual-centre formula](../Coefficient/Centre.md). These terms
enter the connected Tamagawa numbers of Labesse (2004), V.1 and V.4.
The statement is a derived comparison. The formula for the relative
Tamagawa number alone does not give either identification.

Let $G$ be connected reductive over a number field $F$, and let $Q$ be
quasi-split over $F$. A geometric isomorphism $e:G\to Q$ must intertwine
each Galois action up to conjugation by a geometric point of $Q$. For any
choice of a maximal torus $T$ and simply connected derived cover in $Q$, use

$$
 X=X_*(T)/\operatorname{im} X_*(T_{\rm sc}),\qquad
 \widehat Z=\operatorname{Hom}(X,\mathbb C^\times).
$$

Here `centreAction` is the Galois action on $X$. The two conclusions of
`CentreDuality` are as follows.

* There is an identity-inclusion resolution of $G$ for which the adelic-class
  group $H^1_{\rm ab}(\mathbb A_F/F,G)$ is isomorphic to the torsion of
  $X_{\Gamma_F}$. The Lean group is `AmbientClassH1`, computed from the
  shifted complex of adelic classes of the two tori in the resolution.
* The set of classes in $H^1(F,G)$ trivial over the geometric adeles is in
  bijection with the complex characters of $\ker^1(F,\widehat Z)$.
  The left side uses `ShaOne` and the right side uses `Coefficient.kerOne`,
  the kernel of localization for continuous Galois cohomology with discrete
  coefficients. The bijection requires no group law on the left side.

Both conclusions are part of the statement. Two lemmas specialize it.
`ambient` takes the conjugating points from the group descent law of a
`TwistedInnerForm`. `quasiSplit` uses the identity isomorphism and conjugation
by one. Thus the same statement applies to the group of integration and to
the quasi-split endoscopic group, with their respective choices of tori.
