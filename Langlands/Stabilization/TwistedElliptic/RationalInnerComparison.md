# The inner comparison associated with a rational prenorm

`RationalPrenormData.translatedComparison` takes the translated isomorphism
\(e=\operatorname{Int}(w)\psi\) over the algebraic closure. The formulas
`geomIso_trans` and `geomIso_innerIso` give its action on points as
\(g\mapsto w\psi(g)w^{-1}\).

Choose the special pair in the prenorm data and identify \(q\) with
its point. Specialness gives semi-specialness. The equality of the
translated cochain with the cochain of this pair gives local constancy
of \(d_\sigma=w u_\sigma\sigma(w)^{-1}\). Substituting
\(\psi(\sigma g)=u_\sigma\sigma(\psi(g))u_\sigma^{-1}\) shows
\[
  e(\sigma g)=d_\sigma\,\sigma(e(g))\,d_\sigma^{-1}.
\]
The equality of geometric subgroup ranges and the inner discrepancy on
the stable subgroup are exactly the two assertions of `IdentifiesInner`
in the prenorm data. Together these prove `InnerComparison` for \(e\).
`RationalPrenormData.innerComparison` packages this result with the
formula on geometric points.

The four implications `rationalAlignment_of_inner`,
`rationalCorrection_of_inner`, `rationalHomotopy_of_inner` and
`rationalContinuity_of_inner` rewrite the comparison function by this
equality on geometric points before introducing any choices. This
keeps the types of all alignments and corrections over the same
function. Applying the respective general statement with the given
two resolutions then gives its rational specialization.
