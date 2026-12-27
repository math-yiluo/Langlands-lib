# Boundary restriction in relative coroot coordinates

`corootHeight` sends the real coordinate vector $c$ to the full parabolic
height $\sum_\alpha c_\alpha\check\alpha_J$. This is the character logarithm
of the relative parabolic split point $x(c)$ by
`characterLog_relativeParabolicSplitPoint`.

`heightSection_boundary` evaluates `heightSection` at $m k$ with $m$ in the
norm-one Levi and $k$ in the Iwasawa compact, using the prescribed height
`corootHeight fam J c`. The result is
$$
  \sqrt{\delta(c)}\,\psi(x(c)m k),
$$
where the points are mapped to the ambient group and $\delta(c)$ is the real
value of `relativeSplitCoordinateDensity`. The identity is pointwise and
requires no integrability hypothesis.

This follows internally from the height and split integration formulas. The
height of $m k$ is zero, so `heightSection_eq` allows the actual relative split
point as the translating element. The density has complex image equal to the
inverse square of the half-modulus by `relativePositiveDensity_toReal`.
`halfModulus_eq_sqrt` identifies that half-modulus with a nonnegative real,
which fixes the square root and gives precisely the normalizing character.
Finally `heightSection_corootLine` applies linearity of `corootHeight` to
obtain `IsSplitHeightLine` for affine paths of coordinates whenever the
sections lie in the indicated submodule.
