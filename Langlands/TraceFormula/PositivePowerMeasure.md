# Haar measure under powers on a real split torus

For a group with a topological group isomorphism to the multiplicative
notation for `I → ℝ` under addition, `powHomeomorph` identifies the
`l`-th power map for `l > 0` with multiplication by `l` in the additive
coordinates. Inverse coordinates divide by `l`.

`map_pow_haar` proves that the pushforward of any Haar measure is
`l^{-|I|}` times the original measure. The additive coordinate measure is
proportional to Lebesgue measure by Haar uniqueness. The Mathlib
Lebesgue scaling formula for scalar multiplication gives the inverse
Jacobian. Transport back to the group yields `integral_comp_pow_haar`,
the change of variables for positive-point averaging.
