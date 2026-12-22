# Absolute integrability in split coordinates

`LeviCoordinates.weightedProfile` multiplies `splitProfile` by the inverse
parabolic modulus `relativeSplitCoordinateDensity`, evaluated at the vector
of relative coroot coordinates. The reference measure is Lebesgue volume
on that vector space times `leviCompactMeasure`. The latter uses Haar
measure restricted to a rational fundamental domain in the intrinsic
norm-one Levi and probability Haar on the compact subgroup.

`exists_weightedProfile_comparison` applies to any complex function on the
adelic group invariant under left multiplication by the adelic unipotent
radical. Its pullback by `LeviCoordinates.point` is integrable for
`productMeasure` if and only if its weighted profile is integrable. The
first integral equals a positive constant times the second. The constant
is the Haar normalization from `splitMeasure_spec` and is independent of
the function.

This is a change of variables in the product integral of `RelativeLevi`.
Reassociating the product makes the pullback a function of the second
projection alone. The omitted radical fundamental domain has measure one.
The measurable equivalence from coroot coordinates to the relative positive
subgroup transports a multiple of Lebesgue measure to split Haar measure.
Transporting the density along this equivalence and moving it into the
integrand preserves the equivalence of integrability because the density is
measurable and finite everywhere. These steps also give the equality for
Lean's total integral without assuming convergence.

`Ordinary.Truncation.Data.relativeIntegral_weightedProfile` applies the
comparison to the relative integrand for a based action transporting the
standard subgroups. It assumes a continuous compactly supported test, a
continuous circle character trivial on rational points and the canonical
split subgroup, and stability of the selection under the stated rational
radical products and twisted conjugations. `character_radical` applies
`AdelicGroupPoints.adelicRadicalCharacter` to the given parabolic. Thus
`relativeIntegrand_radical_mul` gives invariance. Combining the comparison
with `relativeIntegrand_levi` gives both the integrability criterion on the
parabolic quotient and the formula for `relativeIntegral`, with the same
constant for all characters, tests, selections, parameters and translations
at the given index. The criterion leaves the estimate for the weighted
profile as a separate analytic problem.
