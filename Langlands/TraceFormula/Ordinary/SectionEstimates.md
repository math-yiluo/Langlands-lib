# The fixed-radius expansion from relative traces and estimates on sections

Arthur, *A stable trace formula. I. General expansions*, §3, pp. 47–49,
passes from the noninvariant spectral formula to (3.13) through the
projected formula (3.14) and the splitting in (3.15). The definitions here
organize sufficient hypotheses for that passage in the level model.

For a local spectrum \(J\), `RelativeTraces` requires the integrals of
the relative chamber traces on the chosen coordinates to be ordinary
traces of tests on the smaller Levi. This is the image condition used
for the transforms in (2.3). It also requires measurability of ordinary
traces on the inducing spectrum and joint measurability of the relative
trace there with respect to the representation and the relative twist.
`RelativeTraces.characters` obtains character data for any choice of
height bumps. The identity `LocalSpectrum.weighted` removes the ambient
Fourier integral, so the given image condition suffices. The same identity
and measurability of integration on the relative axis give measurable
weighted characters on the inducing spectrum. Given measurable twist
lists, `RelativeTraces.measurable` uses the support of the coefficient to
extend measurability of the product to the whole representation space.

`ParabolicFactorization.SectionEstimates` gathers local realization of
the sections, identification of the Levi intervals, the outside picture,
derivative bounds and a finite support or summability condition. With
compatible measures, measurable twist lists and almost everywhere
regularity of the inducing branches, `SectionEstimates.estimates` gives
the chamber estimates. Compression follows from realization in stages
and diagonal constituent decomposition. Countability comes from the
discrete labels, and measurability from the preceding product result.

`LocalSpectrum.SectionFormula` assumes these section estimates on all
Levis, the norm-one radius expansion on central translates of the lifts,
and summability on the complementary central characters. Its `radius`
construction applies chamber descent and central projection with common
local character data. `SectionFormula.expansion` then applies the
invariant subtraction theorem, obtaining (3.13) and integrability of
the product of the two norms on each Levi under the stated hypotheses.
The realization, analytic bounds, regularity and initial norm-one formula
for automorphic sections remain inputs to this implication.
