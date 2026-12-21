# Fourier coefficients of weighted traces

Arthur, *Intertwining operators and residues I. Weighted characters*, §7,
p. 50, takes the Fourier coefficient of the weighted character on the
imaginary axis. For general inducing data he takes a mean over small real
shifts. The conventions for the invariant distributions are in *The invariant
trace formula I. Local theory*, §3, pp. 335–336. For the central restriction
and the specialization at zero see *A stable trace formula I. General
expansions*, pp. 26, 38–39 and 88–89.

## Height and character

For a height homomorphism $H$ on $M$ and a subgroup $Z$, `Heights H`
is the image $H(M)$, in multiplicative notation. We use the Pontryagin dual
of $H(M)/H(Z)$ as `Axis H Z`. This incorporates the fixed central character
by retaining only twists trivial on the central heights. `placesAxis` takes
$H$ to be the log-character height at the selected places and $Z$ the
projection of the adelic central subgroup. No choice of a logarithm of a
character of the height image is required.

For a supplied measure on this dual, `coefficient` integrates
$j(\xi)\xi([X])^{-1}$. Multiplication of $X$ by a central height preserves
the phase and the coefficient. At the identity height (additively zero) this
is the plain integral. Its covariance under translating $j$ by $\eta$ follows
by left invariance of the measure and cancellation of $\eta([X])$. The
absolute value of the phase is one. `linearCoefficient` uses integrability
on every test to prove additivity and complex linearity under the integral.

## Chamber prescription

`weight` is the relative volume of the intersection of a chamber with a
ball in the **height** space. The shift $\epsilon_i$ belongs to its real
dual. `sum_weight` adds the volumes of disjoint measurable pieces covering
the ball almost everywhere, assumed of finite positive measure. The formula
in `shifted` is

$$
\sum_i \omega_i e^{-\epsilon_i(X)}
  \int j_i(\xi)\xi([X])^{-1}\,d\xi.
$$

Here $j_i$ is the family along the axis shifted by $\epsilon_i$.
`shifted_one` gives the value at zero, and `shifted_twist` follows by
applying the translation formula termwise. `linearShifted_apply` evaluates
the sum of linear functionals by evaluating each before summing.
`shifted_eq` proves compatibility with a common corrected coefficient when
the weights sum to one and every corrected integral has that value.

The chamber sets, real shifts, measures and traces are inputs. In particular
the formulas do not certify a Haar normalization, regularity of the traces,
smallness of the shifts, or the analytic contour identity used for
compatibility. As usual for the Lean integral, the scalar formulas alone
carry no convergence assertion.
