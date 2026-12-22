# Compact density for the central-character Schwartz space

`archCompactDensity` proves `ArchCompactDensityStatement` of `Archimedean`.
For a real reductive group and the given real reductive quotient with
central kernel, use `archCompactInclusion` of `ArchCompactInclusion`.
This continuous complex-linear map preserves every value and is injective
(`archCompactInclusion_apply`, `archCompactInclusion_injective`).
Continuity follows from the estimate of each weighted mixed derivative
by its supremum on a compact set of representatives at fixed support
modulo the kernel.

`Arch.denseRange_archCompactInclusion` of `ArchTruncation` gives density.
It uses truncation by smooth factors from the quotient, equal to one
on expanding Cartan-length balls. A product rule and a shift of the
weight by one power show convergence in every defining seminorm. The
circle-valued transformation law suffices for the estimates, so the
assumed continuity of the character is unused.

This is the central-character analogue of Knapp, *Representation Theory of
Semisimple Groups* (1986), p. 450, Proposition 12.16(a), for the full space
of smooth tests compactly supported modulo the kernel; approximation by
functions of finite compact type is not part of this statement.
