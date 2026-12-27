# Smooth chamber traces on a union of twist orbits

`OrbitFunction T J` is a complex function on $T\times\mathbb T^J$ with
finite $J$. It is smooth on each torus in the sense of
`IsSmoothFiniteTorusFunction`, so its pullback by `finiteTorusExp` is
smooth. A specified finite set of labels contains every orbit on which
the function is nonzero. Complex conjugation preserves both properties
since it is real linear and continuous.

`ChamberSpectrum R a T J` consists of a `ChamberTrace` for every
parameter $(\tau,z)$. Its assumptions concern the individual chamber
values before summing. For each $\tau$ and parabolic $S$ the function

$$
  (x,\Lambda)\longmapsto c_{\tau,\exp x,S}(\Lambda)
$$

is smooth at each $(x,0)$. For labels outside a fixed finite set, each
chamber function at fixed twist vanishes near $\Lambda=0$. The
neighborhood may depend on the twist and chamber.

`plain` gives an `OrbitFunction` by taking the common value at zero.
The proof picks a chamber using `exists_regular_point` and restricts its
function to the zero section.

For a root set and Levi space of relative rank one, `weighted` also
gives an `OrbitFunction` with the same supporting set. This is a
consequence of `ChamberTrace.weighted_eq_sum_deriv`. Choose one regular
direction $\xi$ for all parameters. Composition with the continuous
linear map $(x,t)\mapsto(x,t\xi)$ gives joint smoothness at $(x,0)$.
`ContDiffAt.fderiv` takes the derivative in $t$ at zero, with evaluation
at $1$ giving smooth dependence on $x$. `smooth_weighted` then uses the
finite sum formula with constant denominators. In `weighted_outside`,
local vanishing along the ray makes every derivative zero by equality
of germs. No uniform radius of vanishing is used.
