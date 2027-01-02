# Absolute orbital integrals for individual Levi cells

For a fixed regular class let $B$ be its full adelic twisted centralizer.
Use `fullOrbitProduct` to project $B\backslash G(\mathbb A)$ onto the
norm-one orbit. The pullback `fullCellWeight` of one signed cell volume is
measurable. Indeed `leviCellWeight_mul` shows that the weight descends to
the norm-one quotient, and the product homeomorphism is measurable.

`cellOrbitalFunction` multiplies this weight by the circle character and
the fixed central average at the twisted conjugate. It vanishes when the
character is nontrivial on $B$. Otherwise left multiplication by $B$
preserves the character and the twisted conjugate. This gives evaluation
on representatives and measurability for continuous characters and tests.
`cellOrbital` integrates this function against the full orbit measure and
includes the Jacobian and rational covolume. It is independent of the torus
section.

Summing the functions over `leviPatterns` gives `fullOrbitalFunction` by
`sum_leviCellWeight`. Summing their norms gives exactly `leviMajorant`
when the character is trivial on $B$, and zero otherwise. This uses the
absolute weight identity of `RegularCellWeight` and the unit norm of
the character.

Under `SplitRegular θ`, the majorant is integrable for continuous compactly
supported tests. Each retained cell therefore has an absolutely convergent
orbital integral. The finite sum can be integrated term by term.
`integrated_regularCells` applies the full orbital identity to the geometric
test space and characters trivial on the rational points and the canonical
positive centre, at every parameter. For a fixed compact test region and
parameter, `sum_norm_cellOrbital_bound` bounds the sum of the norms of the
normalized cell integrals by a constant times the supremum bound of the
test. The triangle inequality and the integral estimate in
`RegularOrbitBound` give a constant independent of the continuous character.
