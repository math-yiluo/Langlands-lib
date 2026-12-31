# Normalized matrix ratios and the canonical weight

This is a sufficient criterion for estimates of the local weight in
Arthur, *A stable trace formula I. General expansions*, §3, pp. 47–48.
The distinction between the ratio of normalized intertwining operators
and the canonical chamber family follows Arthur, *Canonical normalization
of weighted characters*, §2, pp. 4–7, especially (2.3)–(2.6).

`FiniteRatio` gives a square matrix \(A_x(t)\) in a fixed finite dimension
with controlled entries along a ray and \(A_x(0)\) unitary. Its `entry`
is a fixed linear functional of \(A_x(0)^{-1} A_x(t)\).
`MatrixRay.linear` expands a matrix in the elementary matrices, so the
entry has a controlled germ by finite summation and `MatrixRay.ratio`.

`RayFactors` gives the base chamber, directional shifts and controlled
representatives for the quotients of half shifts. `Represents` requires
the input chamber germ on the selected twists to equal the product of
`ShiftRatios.fixed` and a `FiniteRatio.entry`. The fixed scalar includes
the full shift and the Plancherel factor at the half shift. The matrix
and functional may depend on the chamber.

`RayFactors.controlled` assumes a family at each twist, zero outside the
selected measurable set. The proof applies `ShiftRatios.jet_fixed` on
the ray and uses `relative_control` to estimate the corrected scalar.
Multiplying by the controlled matrix entry and applying `RayControl.cut`
gives controlled corrected chambers everywhere. By
`ChamberRay.controlled_corrected` this yields measurability and polynomial
growth of the original induced limit at the intermediate Levi.

`RegularDomain.NormalizedRay` imposes the comparison on pairs of
height-twisted sections at retained twists. `entries` applies the result
to the regular representative, identifying its weighted operator entries
by `Operators.inner_induced`. With the Levi interval correspondence,
compact models and finite profiles, `testBlocks` assembles the finite
blocks for a test. Existence of the specified matrices and scalar
representatives for concrete representations is an assumption here.
