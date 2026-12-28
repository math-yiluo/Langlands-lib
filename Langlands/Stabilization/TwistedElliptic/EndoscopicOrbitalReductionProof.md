# Reduction of the endoscopic orbital comparisons

`endoscopicOrbital_of_parts` proves `EndoscopicOrbitalReductionStatement`.
It assumes `KappaOrbitalStatement`, `HomogeneousMeasureStatement`,
`EndoscopicOriginEllipticStatement` and `EndoscopicStableTransportStatement`.
These hypotheses enter at different points in the argument.

## Descent of charts and automorphisms

Fix an endoscopic group $M$ and write $z_\sigma$ for the central cocycle.
Two adelic points $w,y$ of the central form have the same right descent
factor. Thus $\sigma(wy^{-1})=wz_\sigma(yz_\sigma)^{-1}=wy^{-1}$.
In `chart_bijective`, `exists_extend_of_fixed` descends this quotient to an
adelic point of $M$. This gives a preimage of $w$ in the chart at $y$.
Right cancellation and injectivity of coefficient extension give uniqueness.

For a rational point $p$ of the central form, `exists_adjoint` takes the
quotient $q:M\to M_{\mathrm{ad}}$ by the scheme-theoretic centre using
`adjointQuotientExistence`. Since $q(z_\sigma)=1$, the point $q(p)$ is
Galois fixed. `StableIndexCount.exists_geometricPoint` gives a rational
point $r$ with that geometric image. On each test scheme, the inner action
of the constant point associated with $r$ defines an automorphism. Naturality
of the action assembles these into a group-scheme automorphism $\varphi$
by `isoOfPoints`. Over the algebraic closure the lift $p$ shows that
$\varphi(x)=pxp^{-1}$.

## The moving quotient

The image of a character lies in a commutative group, so evaluating it at
$pxp^{-1}$ gives the same value as at $x$. The source is reduced by smoothness
and the multiplicative group is separated. `SplitExistence.ext_of_extPoints`
therefore gives equality of the two character morphisms.
`adjoint_characterRestrict` deduces that restriction by $\varphi$ is the
identity. Thus `splitDifference` vanishes on the entire real character dual.
Every class modulo its kernel is zero, so the induced endomorphism equals
the identity and is a unit. This proves `splitRegular_adjoint`. At linked
points the ellipticity hypothesis now completes the `Origin` record.

## The stable integral

`OrbitalData.orbital_eq_of_stable` uses the measure-preserving homeomorphism
from the transport hypothesis. Its measurable embedding gives the change of
variables by `MeasurePreserving.integral_comp`. The transported integrands
agree pointwise. The character pairing at $1$ evaluates to $1$ in either
resolution, the signs agree, and the charted endpoints agree. This works for
every function on the central form, hence also for the split average.

For convergence, `OrbitalData.good_average` takes regularity of the coset
volume from `HomogeneousMeasureStatement` and joint properness and continuity
of the pairing from `KappaOrbitalStatement`. By `Origin.fixed`, the fixed
split centre is the full positive split centre. Hence
$(z,c)\mapsto z\,\mathrm{endpoint}(c)$ is proper for the very subgroup used
in the average. Apply `Kappa.integral_comp_of_isProperMap` to the continuous,
compactly supported pullback of the original test. Its integral in $z$ is
continuous and compactly supported in $c$. By `pull_average` this integral
is the averaged test evaluated at the endpoint in the chart.
`Kappa.good_of_pullback` incorporates the weight and gives continuity,
compact support and integrability of the resulting coset integrand.
