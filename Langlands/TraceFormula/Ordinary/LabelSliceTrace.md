# Ordinary traces on a single label at height zero

For a standard family `R : AtZero C`, a label `s`, levels `L` and omitted places
`V`, consider the normalized operators on the height-zero fibre. The datum
`untwistedDatum` presents `ordinaryDatum` with the identity automorphism and
trivial characters visible. The index of regular classes is therefore the one
for `R`. The definition `AtZero.labelSlice` uses `NormalizedDiscrete.sliceDisc`
with the norm-one slice, the full family and its trivial action of the positive
split centre.

Let the integrable adelic test be Fourier regular for this slice and agree
almost everywhere on the fibre with a continuous compactly supported test
\(k\). Write \(dn\) for `ordinaryDatum.fibreHaar` and \(S\) for the set
`labelClasses` of norm-one classes carrying the specified label. Then
`labelSlice_main_trace` gives the ordinary main trace on \(S\) against
\(k\,dn\). For each proper regular index, `labelSlice_proper_trace` gives the
corresponding ordinary trace on \(S\). Its left side spells out the compression
of `sliceProper` to the span of the isotypic parts selected by `s.parts`.
These are individual traces before multiplication by the Weyl weights.

The proof applies the operator and subspace identifications of
`LabelCompression`. The trace equalities use the total operator trace and
require no estimate. The proper compression is trace class exactly when its
ordinary counterpart is. Under the family's translate estimates on \(S\),
`labelSlice_main_traceClass` and `labelSlice_proper_traceClass` obtain trace
class for these zero-fibre operators from `TraceFamily.traceClass` at `none`
and `some i` respectively. These arguments concern a single fibre and make no
assertion of integrability in the frequency variable.
