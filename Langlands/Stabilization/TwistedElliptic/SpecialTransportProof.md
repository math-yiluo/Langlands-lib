# Transport of the special adelic stabilizer measure

`specialTransport` proves `SpecialTransportStatement`. Write \(i:I\hookrightarrow H\)
for the stable inclusion in the connected enlargement, \(B\) for an ambient
inner form, and \(e:B_{\overline F}\simeq H_{\overline F}\) for its comparison.
For an admissible geometric adelic representative \(x\), put
\[
  C(z)=x\,e(z)\,x^{-1},\qquad
  S=\{g\in B(\mathbb A_F)\mid C(g)\in i(I(\overline F\otimes_F\mathbb A_F))\}.
\]
Here and below we extend adelic points to geometric coefficients when
applying \(C\). The main step is a homeomorphism from the subgroup of
\(S\) trivial on a finite set \(s\) of places to the corresponding
subgroup of \(i(I(\mathbb A_F))\).

## Correcting the descent action

Take the adjoint quotient \(\pi:I\to A\) from `adjointQuotientExistence`.
Write \(a(w,t)\) for its action on \(I\), so
\(a(\pi(m),t)=mtm^{-1}\). By `exists_adjointCorrection` there are
geometric adelic points \(m_\sigma\) of \(I\) and \(w\) of \(A\) such that

* the discrepancy for \(\sigma\) acts on \(i(I)\) by conjugation by
  \(i(m_\sigma)\), and
* \(\sigma w=w\pi(m_\sigma)\) after specialization at every place
  outside a single finite set \(s\).

Indeed, the central defect of the cochain disappears in the adjoint
quotient, where `Adelic.crossed_partial_coboundary` supplies the second
identity. For \(t\) trivial on \(s\), `intertwine` proves
\[
   a(\sigma w,t)=a(w,m_\sigma t m_\sigma^{-1}).
\]
At places in \(s\) both sides specialize to the identity. Elsewhere
the equality follows from the second identity and the action law.
Specializations detect equality of geometric adelic points by applying
`eq_zero_iff_specialize` to differences of affine coordinates.

Suppose \(C(z)=i(t)\). By `conjugate_action` we have
\(C(\sigma z)=i(m_\sigma\,\sigma(t)\,m_\sigma^{-1})\).
Since \(m_\sigma^{-1}t m_\sigma\) is still trivial on \(s\), applying
`intertwine` to this point gives
\(a(w,t)=a(\sigma w,m_\sigma^{-1}t m_\sigma)\).
Naturality gives \(\sigma a(w,t)=a(\sigma w,\sigma t)\).
Cancelling the injective maps \(C\), \(i\) and \(a(\sigma w,-)\)
now gives `fixed_iff`,
\[
   \sigma z=z\quad\Longleftrightarrow\quad \sigma a(w,t)=a(w,t).
\]

## The outside homeomorphism

For \(g\) in the outside subgroup of \(S\), write \(C(g)=i(t)\).
Both conjugated transport and the closed inclusion detect triviality
on \(s\). Thus `fixed_iff` applies, and `exists_extend_of_fixed`
descends \(a(w,t)\) to an adelic point of \(I\). Its image under \(i\)
is the forward map. In the reverse direction start with \(i(v)\),
apply \(a(w^{-1},-)\) to \(v\), then apply \(C^{-1}\) to the image.
The same equivalence gives descent to an adelic point of \(B\).
These maps preserve triviality on \(s\). Injectivity of extension and
of \(i\), together with the inverse action law, makes them inverse.

`comparison` proves continuity in both directions using
`GeometricTransport.ContinuousFamily`. For a parameter space \(X\)
one represents a family by a point over
\(\overline F\otimes_F C(X,\mathbb A_F)\). Extended continuous
families of adelic points have this property, and on descended families
it implies continuity. Conjugated transport, the action of a fixed
point and application of \(i\) preserve the property. The closed
immersion lemma `ContinuousFamily.of_map` recovers it on \(I\) from the
family in \(H\). This proves continuity for each composite.

At a place \(p\notin s\), choose a lift \(l_p\) of the specialization
of \(w\) by `localMap_localLift`. The adjoint action is conjugation by
\(l_p\) there. The forward map therefore has the required formula
\[
  g\longmapsto (i(l_p)x_p)\,e(g)_p\,(i(l_p)x_p)^{-1}
\]
after specialization. The homeomorphism is adelic, while each lift
is chosen separately over \(\overline F\otimes_F F_p\).

## Normalization and uniqueness

`specialTransport_of_outsideMap` combines this comparison with
`connectedTamagawa`. Its ambient existence input `enlargementInner`
twists the enlargement by the image of the defining cochain, whose
defect is central. `innerStabilizerClosed` expresses membership in
\(S\) by closed vanishing conditions from the defining ideal of \(i\).
At each place `localChartsAt` descends the geometric stabilizer to a
smooth closed model and compares its differential with that of the
stable inclusion in matched representations. The resulting charts
give the local density ratios.

In `specialTransport_of_localCharts` the outside comparison and these
charts give a box test. Local normalization gives a common positive
scalar multiplying the product of the local ratios in the limits
for an initial Haar measure. `innerTransportReduction` divides by
this scalar. A single test fixes the scale by positivity of the
product. Conjugating the test leaves the factors unchanged and gives
the same limit for a right translate, proving right invariance.
Finally the connected Tamagawa measure is unique, and the normalized
measure satisfies the test of any competing transport, so the same
scale argument proves uniqueness on \(S\).
