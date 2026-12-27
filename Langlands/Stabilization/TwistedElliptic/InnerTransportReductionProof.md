# Normalization from the box comparisons

`innerTransportReduction` proves `InnerTransportReductionStatement`.
The proof uses the geometric tests and common scalar limit of
`InnerTransportTests` as hypotheses. It also assumes existence of
the ambient inner form, closedness of the stabilizer and the connected
Tamagawa theorem. The intermediate theorem `innerTransport_of_tests`
proves the measure clause without the ambient existence hypothesis.

## Fixing the scale

Fix \(Y,x\) as in the statement and write \(S=Y.\mathrm{stabilizer}(x)\).
The ambient adelic group is locally compact and second countable by
affineness and finite type. A closed subgroup inherits these properties.
For a finite set of places \(s\), the subgroup supported outside \(s\)
is the intersection of \(S\) with the kernels of the evaluations at the
places in \(s\). Those evaluations are continuous with Hausdorff targets.
The intersection is therefore closed and has a compact neighbourhood
of the identity.

Let \(d i\) be the measure supplied by `ConnectedTamagawaStatement` for
the connected group \(P.I\). Its covolume condition includes the Haar
property. Choose a left Haar measure \(m_0\) on \(S\). By hypothesis the
box quotients for these two measures have limits \(c A_t\), with a
single \(c>0\) for every test \(t\), where \(A_t\) is `t.factor`.
`quotient_smul` and `HasLimit.smul` pass a nonnegative real scalar
through the pushforward, the real mass quotient and its limit.
Consequently \(m=c^{-1}m_0\) is left Haar and gives limit \(A_t\)
for every test.

For fixed \(d i\), even one test with this limit determines a left Haar
measure. Indeed, `eq_of_limit` writes a competing measure as \(b m\)
using `Measure.isMulLeftInvariant_eq_smul`. Evaluate both limits on
one compact outside neighbourhood. Uniqueness of the real limit yields
\(b A_t=A_t\). Each local ratio is positive by nondegeneracy of the
Gram matrices, so \(A_t>0\), also for an empty exceptional set. Hence
\(b=1\).

## Right invariance

Take a test \(t\) and \(g\in S\). Write \(\phi=\operatorname{Int}(g)\)
on the outside subgroup. `TransportTest.conjugate` replaces the
stabilizer tubes by their conjugates and the outside identification
\(e\) by \(e\circ\phi^{-1}\). `TraceDensityConjugation` supplies the
new geometric correction and shows that the trace factors are unchanged.
The image \(\phi(C)\) is again a compact identity neighbourhood.
The rational box stays the same since
\((e\circ\phi^{-1})(\phi(C))=e(C)\). The new stabilizer box is the
conjugate of the original one by `box_image`.

For any ambient set \(A\), the pushforward of \(m\) by right translation
by \(g\), followed by inclusion, assigns it the mass
\[
 m\{z\in S:zg\in A\}
   =m\{z\in S:g^{-1}zg\in A\}
   =m\{z\in S:z\in g A g^{-1}\}.
\]
`map_right_subtype` uses left invariance for the first equality. The
inclusion of the closed subgroup and right translation are measurable
embeddings, so the pushforward identities work on arbitrary sets.
`quotient_map_right` now identifies the right translate's quotient for
\(t,C\) with the original quotient for the conjugate test and
\(\phi(C)\). Thus the right translate, itself left Haar, gives exactly
the same limit for \(t\). The one-test argument proves right invariance.

## Existence and uniqueness

The test existence hypothesis supplies the data for `IsTransport`,
and the argument above supplies both invariances, a compact outside
neighbourhood and all the required limits. For another transport, the
uniqueness clause of the connected theorem first identifies its rational
measure with \(d i\). Its remaining data form a test \(t'\). The
constructed measure satisfies the comparison for \(t'\) too, so the
one-test argument identifies the two measures. Finally the proof pairs
this conclusion with the assumed ambient existence and closedness.
