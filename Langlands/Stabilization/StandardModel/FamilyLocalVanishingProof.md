# Detecting local factors for the discrete trace and the enlarged sum

`familyLocalVanishing` proves
[`FamilyLocalVanishingStatement`](FamilyLocalVanishing.md).
The assumed [family vanishing theorem](FamilyVanishing.md) asks for
`FactorPlaces` separately for the discrete spectrum and for its enlargement
by the negative eigenspace of a companion involution. A single hypothesis
`ComparisonPlaces` supplies the local data for both applications. The
global labels can change because the proof detects the local factors
afresh in each spectrum.

## From local comparison to individual factors

The lemma `factorsOfComparison` takes any expansion by unitary models with the
given measures. For a prescribed member and finite set of places, take a
witness of `ComparisonPlaces`. Copy its places, data, unit subgroups, local
systems, rows and coordinate maps to the new spectrum. Start with no active
labels. The coordinate and row conditions persist because their fields use
only the local data and the measures. The placement of each nontrivial
critical basis term is unchanged.

The set `fixedLabels` consists of the labels over retained data whose
representations have a nonzero vector fixed by the outside units. This
definition is independent of the initial empty selection.

On each detected label the representation space is nonzero by irreducibility.
Apply `HeckeNonzeroStatement` with the product datum of its target, trivial
central subgroup and separation at the identity. This gives a symmetric
test acting by a nonzero operator. The second clause of
`HeckeFactorDetectionStatement` uses this nonvanishing, unitarity, the
coordinate data, `HeckeFactorOccurrenceStatement` and exhaustion of the
local spectra to give a factor at each selected place. This is precisely
the missing `SingleFactors` condition in `FactorPlaces`.

## Applying the two vanishing implications

Apply `FamilyVanishingStatement` and choose one ordinary model. Its copies
preserve the inner product by isotypic coverage and the spherical copy theorem.
The preceding argument therefore supplies the ordinary place hypothesis.
For each companion use the model supplied on the negative summands. On
the disjoint union of the two spectra, unitarity follows on the first part
from the ordinary model and on the second from `OnSummands`. The Haar
measures are unchanged. A second application of the argument gives the
enlarged place hypothesis.

In each case take the `Vanishes` conjunct. For the ordinary identity the
left side is the full sum of discrete traces. The companion identity adds
$\tfrac18(\operatorname{tr} I(A_b)-\operatorname{tr}(R I(A_b)))$.
Under the respective supplementary identity and the coefficient condition
on central lifts, every selected coefficient vanishes on every away test.
At each simple datum the fibre is empty and the compressed discrete trace
vanishes on all tests. The companion conclusion also gives an empty index
type for the negative summands, zero negative space, $R=1$ and equality
of the endoscopic and operator forms on every test at $b$.
