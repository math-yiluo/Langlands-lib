# Linking the signed trial to an additional class

`correctedUnitaryRealization` proves `CorrectedUnitaryRealizationStatement`.
The frame exists by `MW.Splitting.frame`. The system exists by
`EndoscopicPartition.exists_system` applied to `endoscopicTransport`.
For a supplied corrected indexing of the prescribed system, use
`correctedUnitaryDetection` to get stable measures and a detected signed
trial inside the requested neighbourhood. Choose a normalized endoscopic
family by `correctedMeasures`.

## The link

`Corrected.Unitary.Trial.realize` works for any such choice of measures.
At the rational identity `Indexing.realize` first supplies a resolution.
The trivial orbital character on it has trivial bracket, so the same clause
gives a marked lift and a link to the representative of a stable class in
the system. The marking gives an ordinary prenorm at the identity.
`Corrected.Unitary.uncovered` therefore excludes coverage by an admissible
triple. The lift, this exclusion and the link exhibit the class as an
additional one. The positivity clause of `correctedMeasures` and the two
nonvanishing assertions of `Trial.Signed` apply to the measures already
chosen and to this resolution.

The construction preserves the frame, system and measures by definition.
`Indexing.disjoint` excludes the linked class from the original conorms and
`Realization.zero_fails` rules out the zero target at this datum.

## Application to a fixed family

`Corrected.Unitary.Trial.testCase` takes a signed trial, an indexing, a
matched family and a comparison on that family. It identifies the measures
of the realization with those of the comparison and applies
`Realization.testCase_of_comparison` to the given functions. The construction
of a matching family is a separate mathematical condition.
