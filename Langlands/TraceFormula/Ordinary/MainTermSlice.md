# The main operator at height zero

`Ordinary.mainTerm.sliceMain` is the uncompressed main operator in the
ordinary specialization of `TwistedDiscrete.NormalizedDiscrete.sliceDisc`.
The adelic test $f$ is integrable and satisfies `FourierRegular` on
`ordinaryDatum.normOneSlice`. For $x$ in the canonical automorphic
$L^2$ space, `sliceMain_apply` proves

$$x\longmapsto\int_{G(\mathbb A)^1} f(n)R(n)x\,dn,$$

where $R$ is the canonical right action. Here $dn$ is
`ordinaryDatum.fibreHaar hG e`, the norm-one Haar scaled so its product
with height volume gives adelic Haar under the splitting.

This is the specialization of `ordinaryDatum.slice_operator_apply` in
`Ordinary.ProperTermSlice`. The ordinary intertwiner is the identity.
`Datum.action_lift` gives triviality on the positive lift, since the
ordinary automorphism is the identity. Then `ordinaryDatum.action`
removes the trivial character twist. If a continuous compactly supported
test $k$ on the norm-one group agrees with $f$ there almost everywhere
for $dn$, `sliceMain_eq` identifies this operator with
`(mainTerm hG).operator dn k` by `mainTerm.operator_apply` and equality
of the integrands almost everywhere. No trace-class conclusion is needed
for this identification.
