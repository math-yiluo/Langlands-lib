# Box comparisons for transport to an adelic inner stabilizer

`InnerTransportReductionStatement` isolates the geometric and analytic
inputs for the measure clause of `SpecialTransportStatement`. It is an
internal sufficient criterion derived from `Enlargement.Inner.IsTransport`
in `SpecialTransport`. The original normalization asks for witnesses to
one comparison. The analytic input below asks for agreement across all
choices and allows arbitrary left Haar measures on the two groups.

## Comparison data

Fix the number field, connected reductive group, twisted inner form,
special point, stable model, torus resolution and connected enlargement
\(P\) of `SpecialTransportStatement`. Let \(Y\) be any inner model
of the enlargement and \(x\) any admissible geometric adelic point.
Write \(S=Y.\mathrm{stabilizer}(x)\), and let \(I=P.I\) with its
embedding \(i=P.i\) in the rational enlargement.

`Y.TransportTest x` groups the measure-independent witnesses of
`Y.IsTransport x m` as follows.

* The two closed matrix embeddings of the ambient groups have common
  size and satisfy `Y.Matched`, so they intertwine over the algebraic
  closure under the inner identification.
* For a finite set \(s\) of places, the homeomorphism \(e\) from the
  part of \(S\) supported outside \(s\) to the corresponding part of the
  adelic image of \(i\) satisfies `Y.OutsideMap x s e`. The same adelic
  homeomorphism must admit a geometric local correction at each place
  outside \(s\), fixed for every input at that place.
* The families \(U,V,a\) satisfy `TraceDensity.RatioAt` at each
  \(p\in s\). Thus the two local tubes come from charts of equal
  dimension with nonsingular trace Gram matrices, and \(a_p\) is the
  density on the stabilizer side divided by the one on the rational
  side. Values away from \(s\) are unrestricted.

`InnerTransportTestsStatement` asserts that such data exist for every
choice described above. It makes no measure assertion.

## Uniformity of the limit

For a test \(t\), `factor` is \(A_t=\prod_{p\in s}a_p\). Given measures
\(m\) on \(S\) and \(d i\) on \(I(\mathbb A_F)\), and a compact
neighbourhood \(C\) of the identity in the outside subgroup of \(S\),
`quotient` is
\[
 Q_t(m,d i,C,r)=
 \frac{(\mathrm{incl}_*m)(\mathrm{box}(s,C,U,r))}
      {(i_*d i)(\mathrm{box}(s,e(C),V,r))}.
\]
The outside sets are included in their respective ambient groups.
Lean takes `ENNReal.toReal` on each mass before real division.
`HasLimit` at \(\ell\) requires convergence to \(\ell\) as \(r\)
tends to zero through positive values for every such \(C\).

`InnerTransportDensityStatement` asserts that for arbitrary left Haar
measures \(m,d i\) there is \(c>0\) with
\[
 Q_t(m,d i,C,r)\longrightarrow c A_t
\]
for **every** test and every such outside neighbourhood. The scalar
can depend on the groups, the representative and both measures. It is
independent of the embeddings, exceptional places, charts, outside
identification and neighbourhood. This assertion includes the
substantive compatibility of the local normalizations under changes of
data. Proportionality of Haar measures alone gives no such compatibility.

## Reduction

The reduction states that these two assertions together with
`EnlargementInnerStatement`, `InnerStabilizerClosedStatement` and
`ConnectedTamagawaStatement` imply `SpecialTransportStatement`, all in
the same universe. The motivation is to take the normalized rational
measure, choose a left Haar measure on the closed stabilizer, and divide
it by \(c\). This gives the prescribed limit for every test. Conjugating
a test preserves \(A_t\) by cyclicity of trace and changes its outside
map by precomposition. Thus a right translate can be tested against
the same limit as the original left Haar measure. Positivity of \(A_t\)
then permits cancellation of the Haar scalar, both for right invariance
and for uniqueness against a measure satisfying just one test. The
module states this implication and its inputs separately.
