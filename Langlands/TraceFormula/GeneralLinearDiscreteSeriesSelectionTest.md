# The square-integrable local selection test for `GL_n`

`Langlands.TraceFormula.generalLinearDiscreteSeriesSelectionTest` proves
`GeneralLinearDiscreteSeriesSelectionTestStatement.{u, uV, uW}`. Let `v` be a finite place of a
number field `K`, let `n = r + 1`, and let `ρ` be an admissible irreducible representation of
`G = GL_n(K_v)` that is square-integrable modulo the centre. The theorem gives a locally constant,
compactly supported `φ` on `G`. For every Haar measure on `G`, a unitarizable irreducible
admissible representation that is generic for some unitary additive character of `K_v` and
has nonzero trace at `φ` is equivalent to a unitary unramified determinant twist of `ρ`. On a
nonempty open subset of `G`, the orbital integrals of `φ` are nonzero for every Haar measure on
`G`, right Haar measure on the centralizer, and compatible quotient measure.

## Proof

The Lean term applies `DiscreteSeriesSelection.generalLinearDiscreteSeriesSelectionTestReduction`
to `Langlands.BaseChange.determinantSlicePseudoCoefficientExistence`. The existence theorem is
instantiated at field universe `u` and carrier universe `max u uV uW`. The reduction uses
universe lifts of the two carriers so the result keeps `u`, `uV` and `uW` independent.

Fix a Haar measure `μ₀` on `G`. The existence theorem gives a pseudo-coefficient `f` for the
lift of `ρ` with its unitary central character. The traces of `f` on the admissible inductions
from proper standard block parabolics in the premise vanish. The function is normalized on
determinant slices, and its orbital integrals for `μ₀` are nonzero at regular elliptic elements
in a neighbourhood `U₀` of `1`. The reduction takes `φ = 1_{G¹} f` for the clopen subgroup
`G¹ = {g : |det g| = 1}`.

For selection, covariance under central elements of `G¹` forces any tested representation
with nonzero trace at `φ` to agree with the central character of `ρ` on those elements. An
unramified unitary determinant twist then matches the full central character. The reduction
sums over the `n` choices of the required root at a degree-one element of `K_vˣ`. Orthogonality
of the roots of unity and the determinant-slice normalization show that the sum of the weighted
functions is `n · φ`. Thus at least one of the twists has nonzero trace at `f`. Haar
proportionality gives nonvanishing for `μ₀`, and the twist preserves genericity, admissibility
and irreducibility. The classification of generic representations and induced-trace vanishing
exclude the case of two or more blocks. In the one-block case the matching unitary central
character makes the representation square-integrable, hence tempered, and the pseudo-coefficient
property gives equivalence to the lift of `ρ`. Inverting the twist and descending the
equivalence gives the claimed unitary unramified determinant twist of `ρ`.

For orbital nonvanishing, intersect the interior of `U₀ ∩ G¹` with the open regular elliptic
locus. This intersection is nonempty because regular elliptic elements occur in every
neighbourhood of `1`. Every conjugate of an element of this intersection lies in `G¹`, so the
orbital integrals of `φ` and `f` agree there. If `μ = a · μ₀`, rescaling a
compatible quotient measure by `a⁻¹` gives one compatible with `μ₀` for the same right Haar
measure on the centralizer. The asserted nonvanishing follows by scaling the orbital integral
back by `a > 0`.

## Provenance

Henniart–Lemaire, *Changement de base et induction automorphe pour GL_n en caractéristique non
nulle* (2011), II.5.13–II.5.14 and II.6.7–II.6.9, give the fixed-central-character
pseudo-coefficient argument in their setting. Arthur–Clozel, *Simple Algebras, Base Change,
and the Advanced Theory of the Trace Formula* (1989), Chapter 1, Lemma 6.5 and its proof, use
the corresponding test at the distinguished place. The Library's determinant-unit
restriction and matching twists give selection across the central characters quantified over
here. The proof of determinant-slice existence supplies orbital nonvanishing in characteristic
zero using the Jacquet–Langlands transfer. See the [selection reduction](GeneralLinearDiscreteSeriesSelectionTestReduction.md)
and [determinant-slice existence proof](../BaseChange/DeterminantSlicePseudoCoefficientExistence.md).
