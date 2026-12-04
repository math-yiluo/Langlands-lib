# The σ-stable weak lift at one finite place

`cuspidalCyclicStableWeakLiftAtPlace` proves
`CuspidalCyclicStableWeakLiftAtPlaceStatement.{u,uV,uW}`. The fields are in
universe `u`, and the lower and upper presentations have independent
tensor-factor universes `uV` and `uW`. The input is a cyclic extension `L/K`
of number fields of degree `l ≠ 1` with generator `σ`, compact additive adele
quotients over both fields and cyclic shift splitting at every infinite
base place. The lower cusp has rank `r + 1` with `r ≠ 0`, unitary central
character, and irreducible admissible presented finite components. Two
distinct finite base places split with cyclic shift and have supercuspidal
lower components.

The proof constructs one upper realization and presentation for the specified
finite base place `v`, with arithmetic weak
base change, a unitary central character, a σ-stable isomorphism class,
irreducible admissible finite components, and supercuspidality above both
split auxiliary places. The same presentation supplies both conditional
local conclusions at `v`.

## Normalized comparison and choice of level

`cuspidalCyclicStableWeakLiftAtPlace_of_onSplitCentre` reduces the exact
statement to the case where the lower cusp is trivial on its split centre.
The reduction twists by a unitary power of the idelic norm and untwists over
`L` by the norm pullback of its inverse. The split-centre version uses every
actual spherical spectrum of the lower component at `v` in its spherical
conclusion. This applies even when the lower presentation declares `v`
exceptional.

Choose a finite level `s` containing the two split supercuspidal auxiliaries.
At a nonsplit target `v` that is unramified above and where the lower component
has a spherical spectrum, leave `v` outside `s`. Include `v` in the other
cases. Away from `v`, include all lower exceptional places and all finite
base places with ramification above them. Thus outside `s` all places above
are unramified and every lower component has an actual spherical spectrum.

`cyclicScalarLowerSummandSelection` gives the ordinary summand `Q₀` containing
the given cusp. Its local factors compute the traces of the supplied lower
presentation by `cyclicScalarLowerPresentationFactor`. The spherical unit
acts as projection onto the integral fixed space, which is nonzero outside
`s`. The lower archimedean factors are made nonnegative, with a nonzero
trace at `Q₀`, by `cyclicScalarLowerArchimedeanPositivity`. The factored
comparison at every finite level containing `s` uses one positive coefficient
and normalizes both finite integral subgroups to have Haar mass one by
`cyclicScalarFactoredSpectralComparisonAtLevel`. Its geometric inputs are
`generalLinearBaseChangeGlobalMatching` and
`generalLinearBaseChangeBasePlaceTraceComparison`.

## Selection of a single upper summand

`cyclicLiftMatchedFiniteTests` gives a reference array at `s`. One split
supercuspidal auxiliary supplies the vanishing constant terms, and the other
supplies the elliptic support. At the other places the lower tests have
regular support with norm determinants and the transferred tests are tensors
in the actual completion coordinates. All lower factors have norm determinants
wherever they are nonzero and nonzero trace against the selected lower cusp.
Together with the spherical units outside `s`, this gives a nonzero lower
finite trace product.

`cyclicScalarLiftFibre` separates the comparison by spherical characters,
using `fundamentalLemma` for the spherical insertions. On the lower character fibre the residue-degree powers agree, so the cyclic
cuspidal fibre theorem and norm support give common finite trace factors.
The sum of scaled archimedean traces is positive, which forces an upper
contribution. The upper character rigidity theorem makes this upper fibre a
singleton. The resulting fixed index `Q` has the prescribed composed
spherical characters outside `s`. The same nonzero constant relates its
upper weight to the weight of `Q₀` for all matched norm-supported arrays at
`s`. `cyclicScalarUpperCuspidalPresentation` realizes `Q` as a σ-stable
cuspidal representation with unitary central character and the prescribed
presentation universe.

## Local properties and arithmetic weak base change

Outside `s`, `cuspidalLocalSphericalTrace` identifies the lower trace ratio
with the Satake character of each given actual spherical spectrum.
`cyclicScalarUpperSphericalAtPlace` gives spherical spectra of the actual
upper components, and `IsUnramifiedBaseChangeHom.comp_satake_eq_iff` identifies
their parameters as the lower parameters raised to the respective residue
degrees. Removing the exceptional places of the two presentations leaves a
cofinite set of base places on which the uniqueness of the actual spectra
identifies their supplied arithmetic spectral systems. This is arithmetic
weak base change.

At a split place of the level, `cyclicScalarSplitComponentRecovery` identifies
each upper component, pulled back through the completed inclusion, with the
lower component. The split test varies at that place and all other local
pairs stay fixed. The weight identity holds for every matched norm-supported
array at the chosen level, so recovery chooses reference arrays in both
auxiliary arrangements for the same fixed upper summand. To recover the
component at either auxiliary, use that auxiliary as the elliptic place and
the other auxiliary as the cusp-form place. The lower supercuspidal component
allows elliptic character rigidity on the full determinant group. At a different split target, the first
arrangement allows unrestricted test variation and ordinary proportional
character separation. These identifications give supercuspidality above both
auxiliaries and the split-place conclusion at `v`.

When `v` is split, its spherical conclusion follows by transporting the
actual spherical spectrum through the completed inclusion, which is
bijective and has residue degree one. When `v` is nonsplit, unramified above
and spherical below, the choice of level makes the comparison outside `s`
apply at `v` itself.

The comparison follows Arthur–Clozel, *Simple Algebras, Base Change, and the
Advanced Theory of the Trace Formula* (1989), Chapter I, §6.3, especially
(6.2)–(6.3), printed pp. 54–57. The normalized spherical comparison uses the
base change map of Chapter I, §4. The proof uses archimedean trace positivity
and a single character fibre for both arrangements of the finite tests.
