# Vanishing for integrable orbital pullbacks

`twistedOrbitalIntegral_eq_zero_of_integrable_unipotent` proves that a
measurable function with integrable pullback to the twisted centralizer
quotient has zero orbital integral when its integrals along the prescribed
subgroup translates vanish. The ambient group is locally compact, Hausdorff
and second countable and has a compact open subgroup. The supplied closed
subgroup `U` is normalized by the twisted centralizer `H`. The compactness
hypothesis on `H ∩ U C` for compact `C` controls the centralizer fibers. The
proof uses two-sided Haar measures on the ambient group and `U` and the
supplied compatible measure on the centralizer quotient.

The argument extends the cutoff construction in `UnipotentOrbitalVanishing`
using the Weil formula for integrable functions. For a compact open set `W`
in the exhaustion, `cosetCutoff` is supported on `U W`, is left `U`-invariant,
and has norm integral at most one on each left `H`-coset. The last assertion
follows by integrating the constant inverse of the fiber mass over that
fiber. The compactness hypothesis makes the mass finite.

The Weil formula for the norm shows that the cutoff times the orbital
pullback is integrable on the group. The complex Weil formula along `U`
then gives group integral zero by the supplied translate identities.
The complex Weil formula along `H` identifies the same integral with the
orbital integral restricted to the image of `U W` in the left quotient.
These images form a measurable increasing exhaustion. Convergence of the
restricted integrals gives the result.

The cutoff argument is derived from
`twistedOrbitalIntegral_eq_zero_of_unipotent`. The two forms of the Weil
formula are `IsCompatible.lintegral_eq_lintegral_quotientAverageENNReal`
and `HarishChandraSchwartz.integral_integral_out_eq`.
