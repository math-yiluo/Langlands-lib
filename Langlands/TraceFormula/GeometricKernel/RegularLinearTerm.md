# Equivariance of the linear coefficient of a regular class

Write $d$ for the adelic image of the regular point, $B$ for its full
adelic twisted centralizer and $f^z(g)=f(zg\theta(z)^{-1})$. The
calculation combines quotient measure compatibility and the displacement
formula of `RegularDisplacement` with the integrated test functional.

## The full quotient

The average over the fixed positive centre commutes with the pullback
$f\mapsto f^z$ since every averaging element is central. For the unweighted
orbital integrand this gives
$$
 \phi_{f^z}(Bxz)=\omega(z)\phi_f(Bx).
$$
If $\omega$ restricts nontrivially to $B$, both sides are zero. Otherwise
the assertion follows by evaluating at the displayed representatives.
The right translation preserves `fullOrbitMeasure` by the quotient
integration formula. Thus `regularOrbitIntegral_conjugate` gives the
same equivariance for the integral including the moving centre Jacobian.
These identities hold in arbitrary rank, with the integral interpreted
as the total Bochner integral.

## A linear functional in twisted rank one

Suppose the simple relative roots have one orbit and let $w$ be its
weight. Assume a based action transporting the root data and a twist
fixing the pair. For a continuous circle character trivial on the rational
group and the canonical positive centre, write $J_p$ for `integralFunctional`
of the regular class. Define the complex linear functional
$A=J_{u_1}-J_0$ using `rankOneUnit`, so $w(u_1)=1$. This definition uses
no auxiliary orbital or centre measures.

Under `SplitRegular θ`, the displacement formula gives
$$
 A(f)=c\,\text{regularOrbitIntegral}(s,T,M,\omega,f),
 \qquad J_p=J_0+w(p)A,
$$
where $c$ is `regularSlope` for the orbital measures $M$. The first
identity holds for every choice of compatible measures $T,M$, and for
the second one the proof uses their existence. Equivariance of the
integral gives $A(f^z)=\omega(z)A(f)$. It follows by subtraction that
$J_p(f^z)-\omega(z)J_p(f)$ is independent of $p$.

For the trivial character, `regularLinearTerm_one` identifies $A(f)$
with $c$ times `jacobian θ` times `twistedOrbitalIntegral` of the
fixed-centre average. It proves integrability of `twistedOrbitFunction`
against the full orbit measure by identifying the descended function
pointwise and applying `integrable_regularOrbitFunction`.
