# The measure ratio and the stable elliptic distribution

Labesse, *Stable twisted trace formula* (2004), V.4, pp. 528–529, compares two positive split centres by the conorm. Write $A_L$ for the fixed positive centre of the original group and $A_H$ for the positive centre of the connected group acting on the endoscopic central form.

## Geometric statement

`EndoscopicMeasureStatement` states the existence and uniqueness of the continuous group isomorphism $n:A_L\to A_H$ with continuous inverse and the following graph. For each $z\in A_L$ there is a point $t$ of the marked torus over the geometric adeles mapping to $\psi(z)$ under the inclusion and to $n(z)$ under the quotient to $T_\theta$ followed by its marking in the endoscopic group. Here $\psi$ is the linear part of the inner form isomorphism. Both equalities are checked over the geometric adeles. The hypothesis `SplitRegular` is the invertibility of $\theta-1$ on the moving quotient in V.1. The geometric statement expresses the isomorphism used on p. 529 and is not proved here.

## Measures and calculation

`EllipticEndoscopy.Measures` combines this conorm with the connected Tamagawa measure, the normalized Haar measure on $A_H$, and the stable orbital measures at the relevant classes. `measures_exist` constructs the package conditional on the conorm, measure and orbital statements in its signature. The number `tau` is the connected covolume. `ratio` is the Haar scalar of the target measure relative to the pushforward of the measure on $A_L$.

Given `SplitCentreStatement`, `closed_twistedCentre` identifies $A_L$ with the closed positive image of an actual split component. This gives local compactness, which transfers to $A_H$ along $n$. The induced topology on $A_H$ is second countable. Haar uniqueness and positivity now give `ratio_spec`. Integrating against the scaled pushforward gives `change_integral`, in the direction

$$\int_{A_H}\phi(\zeta)\,d\zeta=c(L,H)\int_{A_L}\phi(n(z))\,dz.$$

This equality uses the totalized Bochner integral and makes no assertion of integrability.

The definitions `coefficient` and `ST` implement the two expressions on p. 528,

$$a(E)=\frac{\tau(L)}{\lambda(E)c(L,H)\tau(H)},\qquad
 ST_e^E(f)=\tau(H)\sum_{\gamma\in\Sigma_{e,L}^H}
 \frac{O^1_\gamma(f_0)}{\widetilde\iota_{H^*}(\gamma)}.$$

Here `twistedTau` uses the Jacobian and the degree-one index of V.2 with the convention of `Prestabilization` for an empty elliptic set. `outerIndex` is the index of inner automorphisms, and `ConormClasses` restricts the sum to stable classes linked to admissible triples. `value` applies the orbital integral to the actual central average. The sum is a `tsum`, with convergence a separate question.

For fixed original measures and fixed marked endoscopic pair, `coefficient_pos`, `coefficient_eq` and `ST_eq` give conditional positivity of the coefficient and independence of the two expressions from the endoscopic package. They use positivity of the indices, uniqueness of the conorm and Haar normalizations, uniqueness of the covolume, and the stable orbital comparison applied at the same representative.
