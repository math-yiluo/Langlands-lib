# Convergence of the ordinary discrete distribution

`canonicalCompactTests` proves that every smooth compact adelic test acts
compactly on the full discrete spectrum of a connected reductive group over
a number field. The proof takes a maximal split torus containing the trivial
cocharacter and then a generic cocharacter of that torus. The Iwasawa compact
from `exists_parabolicIwasawaCompact_positiveTorusCompatible` works with
every associated Siegel setup. A closed matrix embedding of positive size,
the differential commutator for the smooth atlas and `normOneLieAtlas`
provide the remaining data of `canonicalCompactTests_of_iwasawa`.

`DiscreteComponent.compactDiscreteTests` applies this result separately
to the ambient group and to every Levi occurring in a proper term.
The auxiliary choices made to prove compactness can vary with the group.
`DiscreteComponent.finiteProfiles` uses `CompactProfiles` to deduce
finite-dimensionality at fixed radius and fixed Hecke bound for every term.

`DiscreteSystem.IsStandardAtInfinity` records two geometric conditions
on the given system in each component.

* The real span of the Cartan frame contains a complex basis of the Cartan
  whose images at the complexified places are cocharacter directions.
* The compact at infinity for the test space is maximal compact.

These conditions depend on neither the radius nor the test. The theorems
in this namespace deduce trace class of each compressed operator for every
norm-one Hecke lift and the estimates of `DiscreteAt` for every level.
`expansion` and `summable_norm` give the character sum on the support
and its absolute convergence. `expansion_all` extends the sum to the
whole fibre. `lift` allows any lifts with the prescribed central projections.
`normalizedLift_eq` and `normalizedAt_eq` identify the distribution with
the projected normalized sum for any height profiles of `NormalizedSystem`,
including the componentwise fibre Haar conversion in `normalizedLift`.
The deductions use the expansion and comparison theorems of those modules
with the estimates obtained from the finite-dimensional profiles.
