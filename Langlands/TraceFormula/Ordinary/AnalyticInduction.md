# Separation of inducing families by analytic characters

The general-position restriction calculation in Arthur, *A stable
trace formula. I. General expansions*, §3, p. 46, compares discrete
inducing data up to Weyl conjugation. This module supplies an analytic
criterion for the `Separation` hypothesis of `WeylRestriction`.

`AnalyticOnLines` requires a continuous function on a real normed space
to be real analytic on every parametrized affine line. In finite
dimension two such functions differing at a point \(x\) differ almost
everywhere for additive Haar measure. Indeed, for each \(y\) the
restrictions to \(x+r y\) differ at \(r=0\). The one-variable identity
theorem confines their coincidence to a discrete exceptional set.
Fubini gives a nonzero \(r\) for which the restrictions differ for
almost every \(y\). The inverse affine change of variables preserves
null sets. This proof of `AnalyticOnLines.ae_ne` includes the case
where the space consists of one point.

`OutsideData.inducedCharacter` sums a given test evaluation over the
induced multiset with its multiplicities. `WeylInduction.Identifies`
requires that, for two aligned affine parameter charts, equality of
the two tested families for all tests and all parameters implies
conjugacy of the inducing points along the transition. In the absence
of such equality choose one test and one parameter with different
values. Assuming analyticity on lines of every tested family,
`separation_of_characters` gives different values almost everywhere
for that test by the preceding result and the Haar property of the
coordinates. Thus the multisets differ almost everywhere. Analyticity
and identification for the chosen evaluations are inputs to the
criterion.
