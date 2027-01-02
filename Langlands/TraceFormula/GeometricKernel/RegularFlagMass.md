# Absolute bounds on the rational orbit of a regular class

`regularFlagMass` integrates the norm of the flag summand with trivial
character on the quotient of the norm-one group by the rational stabilizer.
Thus the signs have already been summed at each point and the test has
already been averaged over the positive centre. The character has unit
absolute value, so `norm_regularFlag_le` bounds the flag integral of any
circle character by this mass.

Fix the regular point, truncation parameter and compact region $\Omega$ for
the test. The mass integrand is supported in `regularFlagRegion` because a
nonzero average gives a central translate in $\Omega$. The compact cover of
`RegularUnfolding` gives a common compact set of representatives $Y$.
Invariance lets us estimate the summand there. Multiply the bound on flag
weights on $Y$ by the central-average bound of `KernelGrowthBound`, then by
the finite measure of the image of $Y$ in the rational orbit. This proves
`regularFlagMass_bound` with a constant independent of the test.

The inequality uses the totalized integral. For continuous compactly
supported tests `integrable_regularFlagSummand` supplies actual integrability
for the trivial character. For two-sided adelic tests and continuous
characters trivial on the rational points and the canonical positive centre,
`integrated_regularFlag_all` identifies the integrated class with the flag
integral. `integrated_regularFlag_bound` thus gives a sup norm estimate
uniform in these characters. It requires no hypothesis on the action of
the twist on the moving part of the split centre.
