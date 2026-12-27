# The rational GL₂ exchange with an algebraic central torus

Take \(G=\mathrm{GL}_2\) over \(\mathbb Q\) with the standard test compacts.
Let \(j:T\hookrightarrow G\) be a closed central torus and \(\zeta\) a
continuous unitary character trivial on \(T(\mathbb Q)\). Fix a Haar
measure on \(T(\mathbb A)^1\), height coordinates, a Cartan frame, a radius
\(t\) and a level \(B\) for `CentralTorus.datum`.

`RationalGLTwo.torusAt` is the linear proper term on this level. It uses
Borel structures on the quotients. The compactness of the principal
quotient and the compatibility of the quotient measures follow from the
torus construction. Let \(g\) be any norm-one lift of the extension of
\(f\) by the outside unit. Write \(g_z(x)=g(j(z)x)\) and let \(R_t\) be
the trace of the exchange compressed to the radius \(t\) selection, with
the norm-one measure `ordinaryDatum.fibreHaar`. Then `torusAt_lift` gives
\[
 \mathrm{torusAt}_t(f)=
 \frac14\int_{T(\mathbb Q)\backslash T(\mathbb A)^1}
               R_t(g_z)\zeta(z)\,d\bar z
 =\sum_{\pi\in\mathrm{support}_t(B)}
     \bigl(a_{\rm disc}(\pi)-m(\pi)\bigr)\operatorname{tr}\pi(g).
\]
Here \(d\bar z\) is the probability obtained from the intrinsic rational
quotient Haar measure, and \(m\) denotes the main coefficient.
The support is the central, unramified support of the difference defined
in `RationalGLTwoProjection`. The theorem gives traceability there and
convergence of the character sum. `torusAt_eq` uses the level's linear
lift, which exists for every test in its space.

The proof uses triviality of the principal action on the exchange term
of `RationalGLTwo.component`. `torus_integrable` pulls back integrability
of the translated exchange trace times the character along the
measure-preserving quotient homeomorphism. The trace and character
descend separately, so this pullback agrees pointwise with the displayed
integrand. `CentralTorus.projected` then changes variables in
`properAt_lift`, and `properAt_expansion` supplies the series. These
arguments concern the proper contribution alone.
