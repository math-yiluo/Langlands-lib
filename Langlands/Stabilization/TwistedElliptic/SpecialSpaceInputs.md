# Geometric inputs for the special adelic space

This module states six propositions about a connected enlargement, the adelic
chart of a twisted inner form and the adelic homogeneous space at a rational
prenorm. They are used for the special adelic space \(A(\mathbb A_F,\delta^*,L)\)
of `SpecialSpace`: the first three for its descent, the last three for its
comparison with the original adelic homogeneous space (Labesse, *Stable twisted
trace formula: elliptic terms*, J. Inst. Math. Jussieu 3 (2004), §IV.2,
pp. 513–514, and §V.3, pp. 525–526). Each proposition quantifies over a number
field \(F\) in one universe. The module states the propositions and does not
prove them.

## Notation

Notation follows `SpecialSpace.md` and `ObstructionClass.md`. Write
\(B=\overline F\otimes_F\mathbb A_F\) for the geometric adeles (`GeomAdeles`) and
\(\Gamma=\mathrm{Gal}(\overline F/F)\) with its Krull topology (`Gal`). The group
\(\Gamma\) acts on \(B\)-points through the first factor of \(B\) (`action`), and
on geometric points by \(g\mapsto\sigma(g)\). The diagonal map
\(G^*(\overline F)\to G^*(B)\) is `diagonal`.

For an enlargement `P` of IV.2, write \(G_1^*\) for the enlarged group `P.H`,
\(j:G^*\to G_1^*\) for `P.j`, \(I_1^*\) for the connected stable group `P.I` with
\(i:I_1^*\to G_1^*\) (`P.i`), \(S_1\) for the stable torus `P.S`, and
\(\theta_1^*\) for `P.twist`; \(\theta^*\) is the twist of the quasi-split chart
`L`. The special point is \(\delta^*=q\in G^*(\overline F)\), read in
\(G_1^*(B)\) as \(j(q)\) (`P.constantPoint q`). In formulas in \(G_1^*(B)\) the
maps \(j\) and `diagonal` are suppressed when no confusion arises.

For a twisted inner form \(D\) (`TwistedInnerForm`) write \(\psi\) for its
group isomorphism over \(\overline F\), \(r\in G^*(\overline F)\) for the image of
the rational origin, \(\varphi(p)=\psi(p)\,r\) for the chart (`phi`), and
\(u_\sigma,z_\sigma\) for its cochains. On adelic points,
`phiAdelic` is \(\varphi_{\mathbb A}(\delta)=\psi(\delta)\,r\in G^*(B)\) for
\(\delta\in G(\mathbb A_F)\). Twisted conjugation in the chart is
\(g^{-1}\,p\,\theta(g)\) (`TwistedSpace.conj`).

## Descent of the special space

* `EnlargementWideContinuityStatement`. For every \(x\in G_1^*(B)\),
  \(c\in I_1^*(B)\) and \(s\in S_1(B)\), the maps \(\sigma\mapsto\sigma(x)\),
  \(\sigma\mapsto\sigma(c)\) and \(\sigma\mapsto\sigma(s)\) on \(\Gamma\) are
  locally constant.

  *Why.* The groups \(G_1^*\), \(I_1^*\) and \(S_1\) are affine of finite type
  over \(F\). A \(B\)-point is an \(F\)-algebra map from a finitely generated
  coordinate ring to \(B=\varinjlim_{F'}F'\otimes_F\mathbb A_F\), so it factors
  through \(F'\otimes_F\mathbb A_F\) for a finite extension \(F'\subset\overline F\)
  of \(F\). The open subgroup \(\mathrm{Gal}(\overline F/F')\) fixes the point, so
  the orbit map is constant on its cosets.

* `EnlargementTwistedConjugationStatement`. For every \(c\in I_1^*(B)\),
  \[
    i(c)^{-1}\,\delta^*\,\theta_1^*(i(c))=\delta^*,
  \]
  and for every \(x\in G_1^*(B)\),
  \(x^{-1}\,\delta^*\,\theta_1^*(x)\in j(G^*(B))\).

  *Why.* The multiplication \(Z_1\times G^*\to G_1^*\) of the enlargement is
  flat, surjective and locally of finite presentation (the fields `flat`,
  `surjective` and `presentation`), so fppf locally \(x=z\,j(g)\) with \(z\) in
  the central torus \(Z_1\) (`central`), fixed by \(\theta_1^*\) (`onCenter`).
  Since \(j\circ\theta^*=\theta_1^*\circ j\) (`onGroup`),
  \(x^{-1}\delta^*\theta_1^*(x)=j(g^{-1}q\,\theta^*(g))\) locally, and
  membership in the closed subgroup \(j(G^*)\) (`closedJ`) descends along fppf
  covers. For \(c\in I_1^*\), write \(i(c)=z\,j(g)\) locally in the same way.
  Since \(Z_1\subset I_1^*\) (`contains`), \(j(g)\) lies in
  \(I_1^*\cap j(G^*)\), which is the image of the stable centralizer \(I^*\) of
  \(q\) (`restrict`). The stable centralizer lies in the twisted centralizer of
  \(q\), so \(g^{-1}q\,\theta^*(g)=q\), and the identity follows.

* `AdelicChartDescentStatement`. For \(\delta\in G(\mathbb A_F)\) and every
  \(\sigma\in\Gamma\),
  \[
    \sigma(\varphi_{\mathbb A}(\delta))=u_\sigma^{-1}z_\sigma\,
      \varphi_{\mathbb A}(\delta)\,\theta^*(u_\sigma).
  \]
  Conversely, every \(g\in G^*(B)\) with
  \(\sigma(g)=u_\sigma^{-1}z_\sigma\,g\,\theta^*(u_\sigma)\) for all \(\sigma\)
  is \(\varphi_{\mathbb A}(\delta)\) for some \(\delta\in G(\mathbb A_F)\).
  Moreover \(\varphi_{\mathbb A}\) and the diagonal map
  \(G^*(\overline F)\to G^*(B)\) are injective.

  *Why.* This is the adelic form of Labesse, Lemma III.2.2 (p. 499), whose
  proof rests on the identity
  \(\varphi(\delta)=z_\sigma^{-1}u_\sigma\,\sigma(\varphi(\delta))\,u_\sigma^{-1}\)
  in twisted-space notation for \(\sigma(\delta)=\delta\); Labesse applies it to
  adelic points in V.3 (p. 525). The identity combines the two descent
  identities of the inner form, read on \(B\)-points: `group_descent` gives
  \(\sigma(\psi(\delta))=u_\sigma^{-1}\psi(\delta)\,u_\sigma\) for a Galois fixed
  \(\delta\), and `space_descent` at the identity point gives
  \(\sigma(r)=u_\sigma^{-1}z_\sigma\,r\,\theta^*(u_\sigma)\); the cochain \(z\) is
  central. For the converse, write \(g=\psi(y)\,r\) with \(y\in G(B)\). The same
  two identities turn the hypothesis into \(\sigma(y)=y\) for all \(\sigma\), and
  \(G(B)^{\Gamma}=G(\mathbb A_F)\) because \(B^{\Gamma}=\mathbb A_F\) and \(G\) is
  affine. Injectivity holds because \(\mathbb A_F\to B\) and
  \(\overline F\to B\) are injective, \(G\) and \(G^*\) are affine, and \(\psi\) is
  an isomorphism.

## Comparison at a rational prenorm

The last three propositions take the hypotheses of `RationalComparison` in
`SpecialSpaceStatement`. The point \(q=\delta^*\) is special
(`IsSpecialPoint`). The point \(\delta=p\in G(F)\) is
\(\theta\)-quasi-semisimple. A geometric point \(w\in G^*(\overline F)\) satisfies
\[
  w\,\varphi(\delta)\,\theta^*(w)^{-1}=\delta^*
\]
(`translate`), and the cochain \(a_\sigma=w\,u_\sigma\,\sigma(w)^{-1}\)
(`translatedCochain`) is the cochain of a special \(L\)-pair with point
\(\delta^*\). The correspondence and endpoint propositions also assume that
\(G\) is connected reductive, so that the stable centralizer \(I_\delta\) of
\(\delta\) (`stableι`) is defined.

A point \(x\in G_1^*(B)\) is a transporter to \(\delta'\in G(\mathbb A_F)\)
(`IsTransporter`) if
\[
  x\,\varphi_{\mathbb A}(\delta')\,\theta_1^*(x)^{-1}=\delta^*,\qquad
  x\,u_\sigma\,\sigma(x)^{-1}=b_\sigma\,c_\sigma,
\]
with \(b\) a locally constant cochain in the centre \(Z_J(\overline F)\) of
\(J_{\delta^*}\) and \(c\) a locally constant cochain in \(I_1^*(B)\). The point
\(x\) is admissible (`Admissible`) if
\(x\,u_\sigma\,\sigma(x)^{-1}\in b_\sigma\,I_1^*(B)\) for a locally constant
cochain \(b\) in \(Z_J(\overline F)\) with
\(\sigma(\delta^*)=z_\sigma\,b_\sigma^{-1}\delta^*\,\theta^*(b_\sigma)\).

* `RationalBasePointStatement`. The point \(w\), read in \(G_1^*(B)\), is a
  transporter to the adelic point of \(\delta\) (`adelicPoint`), and one of its
  factorizations (`Factorization`) represents the trivial class of
  \(H^0_{\rm ab}(\mathbb A_F/F,I^*\backslash G^*)\).

  *Why.* The first equation of a transporter is the hypothesis on \(w\), read
  through the diagonal map, since \(\varphi_{\mathbb A}\) of the adelic point of
  \(\delta\) is the diagonal image of \(\varphi(\delta)\). For the second,
  \(w\,u_\sigma\,\sigma(w)^{-1}=a_\sigma\) is the cochain of a special pair, which
  splits as \(a_\sigma=b_\sigma c_\sigma\) with \(b_\sigma\in Z_J(\overline F)\)
  and \(c_\sigma\in I^*(\overline F)\) (Labesse, Lemma III.4.4, p. 504), and
  \(j(I^*)\) lies in \(I_1^*\). The cochains \(b\) and \(c\) can be chosen to
  depend only on \(a_\sigma\), hence locally constant. As
  Labesse observes at the start of the proof of Theorem IV.2.2 (p. 514), when
  \(\delta^*\) is the prenorm of a rational element all the cochains
  \((x,u,a,\xi)\) can be taken with values in groups over \(\overline F\), and
  then the class \([e]\) is trivial. In the coordinates of `ObstructionClass`, a
  factorization of \(w\) with geometric factors has a triple of adelic classes
  whose components are trivial.

* `RationalCosetCorrespondenceStatement`. An adelic coset \(c\) of the stable
  centralizer, a point of \(H^0(\mathbb A_F,I_\delta\backslash G)\)
  (`AdelicCoset`), corresponds to \(x\in G_1^*(B)\) (`Corresponds`) if
  \[
    y\in c\iff w\,\psi(y)\,x^{-1}\in I_1^*
  \]
  for every point \(y\) of \(G\) over every scheme over \(B\). Then:
  every adelic coset corresponds to an admissible \(x\); if \(c\) corresponds to
  \(x\), the points corresponding to \(c\) are exactly the \(x'\) with
  \(i(I_1^*(B))\,x'=i(I_1^*(B))\,x\); every admissible \(x\) corresponds to an
  adelic coset; and a point corresponds to at most one adelic coset.

  *Why.* This is the bijection
  \(H^0(\mathbb A_F,I_\delta\backslash G)\to A(\mathbb A_F,\delta^*,L)\),
  \(y\mapsto w\,\psi(y)\), of Labesse §V.3 (pp. 525–526), taken at the base point
  \(w\): two representatives of points of \(A(\mathbb A_F,\delta^*,L)\) differ by
  \(x'=x\,\psi(y)\) with
  \(\psi(y\,\sigma(y)^{-1})\in x^{-1}I^*(\overline{\mathbb A}_F)\,x\). An adelic
  coset is given by its local representatives, so `Corresponds` tests the formula
  on every scheme over \(B\) and does not require a lift of the coset to a point
  of \(G\). A representative in \(G_1^*(B)\) itself exists because \(I_1^*\) is
  connected, so that its torsors over \(B\) are trivial. This is why Labesse
  passes to the connected enlargement \(I_1^*\subset G_1^*\) in IV.2 (p. 513):
  computations with \(\overline{\mathbb A}_F\)-points require complexes of
  connected groups.

* `RationalCosetEndpointStatement`. If an adelic coset \(c\) corresponds to
  \(x\), then for every \(\delta'\in G(\mathbb A_F)\), \(\delta'\) is the
  endpoint of \(c\), that is \(\delta'=y^{-1}\delta\,\theta(y)\) for every local
  representative \(y\) of \(c\) (`AdelicCoset.HasEndpoint`), if and only if \(x\)
  is a transporter to \(\delta'\).

  *Why.* In Labesse V.3 (p. 525) a representative \(x\) of a point of
  \(A(\mathbb A_F,\delta^*,L)\) determines \(\delta_x\in L(\mathbb A_F)\) with
  \(\varphi(\delta_x)=x^{-1}\delta^*x\) in twisted-space notation; this
  proposition says that \(\delta_x\) is the endpoint of the adelic coset
  corresponding to \(x\). Let \(y\) be a local representative of \(c\). Locally
  \(w\,\psi(y)=k\,x\) with \(k\in I_1^*\). The chart is equivariant
  (Labesse III.2), so
  \(\varphi(y^{-1}\delta\,\theta(y))=\psi(y)^{-1}\varphi(\delta)\,
  \theta^*(\psi(y))\) and
  \[
    x\,\varphi(y^{-1}\delta\,\theta(y))\,\theta_1^*(x)^{-1}
      =k^{-1}\,\delta^*\,\theta_1^*(k)=\delta^*
  \]
  by `EnlargementTwistedConjugationStatement`. This is the first equation of a
  transporter for \(\delta'=y^{-1}\delta\,\theta(y)\), and that equation
  determines \(\delta'\) because \(\varphi_{\mathbb A}\) is injective. For the
  second, the descent identity of \(\psi\) gives
  \[
    x\,u_\sigma\,\sigma(x)^{-1}
      =k^{-1}\bigl(w\,\psi(y\,\sigma(y)^{-1})\,w^{-1}\bigr)\,a_\sigma\,\sigma(k).
  \]
  Here \(y\,\sigma(y)^{-1}\) lies in \(I_\delta\), which
  \(\mathrm{Ad}(w)\circ\psi\) carries onto \(I^*\) because \(w\) carries
  \(\varphi(\delta)\) to \(\delta^*\), and \(a_\sigma=b_\sigma c_\sigma\) as for
  the base point, with \(b_\sigma\) central in \(J\) and commuting with
  \(I_1^*\).

The three comparison propositions spell out the three parts of
`Enlargement.RationalComparison`: the rational base point with its trivial
class, the identification of \(H^0(\mathbb A_F,I_\delta\backslash G)\) with the
special space by \(y\mapsto w\,\psi(y)\), and the equality of endpoints.
