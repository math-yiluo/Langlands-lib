# Normalized trace products imply the diagonal comparison

`innerTamagawaDensityReduction` proves `InnerTamagawaDensityReductionStatement`.
The arithmetic hypothesis is `ConnectedTraceProductStatement`. In particular,
identifying a trace product with the measure of the prescribed cohomological
covolume is an input to this implication.

## Common character module

Let \(A\) denote the rational stabilizer model, \(I\) the model on the
other side, and \(f:A_{\bar F}\to I_{\bar F}\) the isomorphism supplied by
`BaseIdentification`. Pullback of characters along \(f\) is an additive
isomorphism with inverse pullback along \(f^{-1}\). For a geometric point
\(x\) and a coefficient automorphism \(\sigma\), the points
\(f(\sigma x)\) and \(\sigma f(x)\) differ by conjugation. Evaluating
\(\sigma\chi\) at them therefore gives the same value, namely
\(\sigma(\chi(f(x)))\). Every geometric point has the form \(\sigma x\),
and equality of evaluations implies equality of characters by reducedness,
finite type and separatedness of the target. This proves
`sameCharacters_of_inner`, so the product hypothesis gives a common family
of parameter volumes for \(I\) and \(A\).

## Comparing slices

In any two charts of common dimension from `LocalRatio`, divide the two
limits of mass over parameter volume. The target density is strictly
positive, so the common parameter volume is eventually nonzero and cancels.
This gives `LocalTraceMeasure.ratio`. At exceptional places the resulting
limit is precisely the trace factor specified by the test.

At an outside place transport a nonsingular source chart through the
one-place comparison. The relation between matched matrices holds over a
tensor product in which the completion injects. Project back by a linear
functional taking one to one, as in `Chart.transfer`. Invariance of trace
under conjugation gives equality of the two Gram matrices by
`Chart.transfer_gram`. Thus the mass ratio on this chart and its image tends
to one. By `image_mass_of_ratio_one`, proportionality of Haar measures then
gives equality of real masses on all corresponding subsets. This is
`preserves_of_trace`.

## Determining the outside scalar

Let \(s\) be the exceptional set. The outside isomorphism scales real masses
by some positive constant \(c\). Because each outside slice is preserved,
`BoxMeasures.Scales.restrict` gives the same constant for every larger
finite set \(t\). Choose ambient compact identity neighborhoods \(C,D\)
witnessing the two unit limits. By `OutsideEquiv.eventually_image` the
restricted isomorphism eventually identifies the sections of \(C\) and \(D\)
on the two outside subgroups. Hence their masses satisfy
\[
  m^t(C\cap S^t) = c\,n^t(D\cap T^t)
\]
for all sufficiently large \(t\). Both masses tend to one, so \(c=1\).
This proves `BoxMeasures.UnitLimit.scales`. The finite box formula now gives
`limit_of_trace_products` for every compact outside identity neighborhood,
with just the exceptional factors remaining.

## Identifying the measures

Apply the arithmetic hypothesis with the given positive connected orders
and the two closed matrix representations of the test. Uniqueness at fixed
strip covolume identifies the resulting global measures with the specified
measures on \(A\) and \(I\). The subgroup equality in `BaseIdentification`
then puts the source product measure on the actual stabilizer. It has the
same test limit as the given Haar measure. `TransportTest.eq_of_limit`
identifies these two measures, which gives the required equality after
pushing into the ambient adelic group. No special-space measure comparison
is used.
