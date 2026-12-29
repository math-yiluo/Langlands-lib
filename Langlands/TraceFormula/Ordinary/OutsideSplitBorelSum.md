# Outside spectral sums for the upper Borel of SL₂

Use `Upper.testChart` with an archimedean maximal compact from the test
data. For a number field \(F\), an ordinary Hecke test \(f\) on
\(\mathrm{SL}_2(\mathbb A_F)\), and \(a=\mathrm{adelicCoordinate}(m)\),
the torus test is
\[
 |a|_{\mathbb A_F}\int_{U\times K} f(k^{-1}i(m)uk)\,d(du\otimes dk).
\]
Here \(du\) is finite on compact sets and \(dk\) is finite.
`smooth_test` proves adelic smoothness by applying
`smooth_descend_ordinary` to the algebraic diagonal map and the
coordinate character. The smoothness dimensions come from reductivity
of the two groups.

For the remaining results take \(F=\mathbb Q\) and assume \(du\) is
s-finite. For a torus discrete component \(D\), index the sum by pairs
\(p=(t,\pi)\) with \(\pi\) in `D.support t`. At
\(x\in\mathrm{axis}\cap L^\perp\), `term` is the product of the
discrete coefficient of \(\pi\), a weight \(r(t,\pi,x)\), and the
operator trace of `inducedOp` for the orbit character twisted at \(x\).
The operator acts on the full \(L^2(K,dk)\). These results allow the
measures above without asserting that they implement an Iwasawa
integration formula.

Take \(L\in\mathrm{leviSpaces}(\mathrm{roots},\mathrm{axis})\).
For any additive Haar measure on the indicated parameter space,
`term_absolute` shows that the sum of the integrals of absolute values
is finite for `radiusWeight` at \(V\). It also proves integrability of
the pointwise sum and interchange of summation and integration.
For \(V\subseteq T\), `change_absolute` gives the same conclusions
for each `changeWeight` indexed by a pair of Levi spaces in the
subsystem at \(L\). `term_split` expresses the integrated sum at \(V\)
as the finite sum over these pairs of the corresponding integrated
sums. These are specializations of the outside weight calculations
in `OutsideSplitInduction` for Arthur, *A stable trace formula I*,
§3. The two inputs for the specialization are `smooth_test` and
`testChart_infinite`.
