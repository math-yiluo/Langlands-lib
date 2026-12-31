# The regular signed-length orbital integral at every parameter

Work in twisted rank one with a regular class and a pair of opposite
minimal Levi walls. Such a pair exists whenever the centralizer parameter
space is nontrivial, by `nonempty_rankOnePair`.

`FlagMeasures.rankOneOrbital` uses the full adelic twisted centralizer
quotient. It multiplies the quotient integral by the moving-center
Jacobian and the compact-part covolume. If the character is nontrivial
on the centralizer, the integrand is zero. Otherwise it is the product
of the signed length at the norm-one argument, the character at the
full representative and the fixed-center average of the test function
at its twisted conjugate. `rankOneOrbitalFunction_mk` verifies this with
any representative written as a positive central factor times a
norm-one argument.

`FlagMeasures.integrated_regularRankOneOrbital` assumes split regularity
of the twist and a continuous character trivial on rational points and
the positive split center. For every test in `tests F G` and every
truncation parameter the integrand is integrable and the resulting
orbital integral equals the integrated regular class kernel.

This internal form of the regular geometric expansion uses two deep
samples. At deep parameters the full orbital identity and the signed
length calculation give the result directly. At any parameter $p$,
choose a step $u$ such that $p+u$ and $p+2u$ are deep. Affine dependence
of the length gives its value at $p$ as twice the first sample minus the
second. This proves independence of the model, torus section, orientation
and norm-one orbit representative by comparison with the height weight
at deep samples. The same identity for the integrand gives absolute
convergence. Linearity of integration and degree-one extrapolation of
the integrated class polynomial finish the proof. The signed length
therefore also works at zero without an additional limiting integral.
