# Removing determinant norm twists from a regular trace sum

`Langlands.TraceFormula.regularTraceSumDeterminantUntwist` proves
`RegularTraceSumDeterminantUntwistStatement`. The lower representations
are a finite family, and the upper representation has a σ-intertwiner
after twisting. The lower twisting character factors through the
determinant, and the upper character factors through the determinant
and then the norm of the cyclic algebra. Both characters have open
kernels.

The upper character is σ-invariant, so its scalar cancels from the
intertwining equation. The same linear equivalence is an intertwiner
of the original upper representation. The determinant norm formula
shows that the twisting characters agree at associated pairs.
Multiplying a concordant pair of tests by the inverse characters
preserves concordance and the support conditions. Apply the twisted
trace identity to the weighted pair. The inverse weights cancel the
twists in the integrated actions for the twisted term and each
ordinary term. This gives the identity for
the original representations with the same measures and coefficients.

This extends the argument of `HasEllipticTraceIdentity.of_determinantNormTwist`
to the finite sum on regular norm-determinant pairs in
`CyclicStableCuspidalSpectralComparisonStatement`. The determinant norm
relation comes from the cyclic product defining the norm of an element,
and the cancellation uses the distribution formula for character
twists in `Langlands.BaseChange.TwistedCharacter.TwistRegularity`.
