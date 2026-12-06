# Cyclic stable descent with its fibre at two non-split supercuspidal places

`Langlands.TraceFormula.cyclicStableCuspidalDescentFibreAtNonsplitPlaces` proves
`CyclicStableCuspidalDescentFibreAtNonsplitPlacesStatement.{uF, uE, uV, uW}` at four
independent universes. This is the two-place supercuspidal case of Arthur–Clozel,
Chapter III, Theorem 4.2(d), printed p. 202. The two non-split places may be ramified.
[Statement and sources](CyclicStableCuspidalDescentFibreAtNonsplitPlacesStatement.md)

The Lean proof applies `cyclicStableCuspidalDescentFibreAtNonsplitPlacesReduction` to
`Langlands.BaseChange.twistedSupercuspidalCuspFormMatching.{uF, uF, uF}`. The matching
theorem supplies concordant cusp forms with nonzero twisted trace for the local
supercuspidal representations. The reduction uses the simple trace comparison at
the two given places to obtain a cuspidal class with unitary central character whose
weak base change is the given class. Its universe transport places the local matching
input in the universe `uF` of the base number field.
[Local matching](../BaseChange/TwistedSupercuspidalCuspFormMatching.md),
[Two-place descent and fibre reduction](CyclicStableCuspidalDescentFibreAtNonsplitPlacesReduction.md)

Twisting the descended class by the powers of the norm-kernel character preserves
its weak base change. The fibre reduction uses Arthur–Clozel, Theorem III.3.1, to
exhaust the cuspidal classes with this weak base change by those twists. The
singleton case of the pair multiplicity formula from Lemma III.4.3 excludes
nontrivial norm-kernel self-twists and gives distinctness of the exponents in the
stated range.
[Fibre and uniqueness of the twist](../Automorphic/Unramified/CyclicCuspidalDescentFibre.md)
