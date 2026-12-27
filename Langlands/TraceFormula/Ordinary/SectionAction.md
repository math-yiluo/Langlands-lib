# Matrix coefficients of local sections

In Arthur, *A Stable Trace Formula I*, §3, pp. 48–49, the local
operator at an intermediate Levi acts on induced sections. This module
extends the central quotient computation of `LevelCoefficients` to
possibly reducible representations. The comparison uses the outside
unit of §1, p. 14.

Write $D$ for the local height subgroup, $Z_V$ for the local centre
specified by the datum and $H$ for the global norm-one group. A
`SectionAction` is a complex representation $P$ of $D$ on an inner
product space with continuous orbits and action by $\zeta_V$ on $Z_V$.
`matrix` descends

$$
 y\longmapsto f(y)\langle u,P(y)v\rangle
$$

to $Z_V\backslash D$ by the inverse central equivariance of $f$. Assume
the local space is complete and use the compatible measures of
`Level.Measures`. To prove `matrix_integrable`, lift the local test to a
compactly supported continuous function and apply `CentralLift.inner_integrated`
on the entire space. Its quotient integrand agrees with the descended
function by the projection formula for the lift.

Let $i$ be a linear isometric embedding into the space of a representation
$\rho$ of $H$. Assume its image is fixed by $K^V$. `Localizes` asks that
$\rho(x)iv=\zeta^V(z)iP(y)v$ when $x_V=y\in D$ and $x^V=z\in Z^V$.
`mul_outside` removes a left factor in $K^V$ from $x^V=kz$ and applies
fixedness to get the same identity. `matrix_eq` cancels this central
scalar against the outside unit in the projected norm-one lift on
`levelSet`.

Suppose the ambient space is complete, $\rho$ has continuous orbits
and the prescribed central action on $Z\cap H$, and the compatible
global quotient measure satisfies `AtLevel`. Then `Localizes.inner_lift`
gives

$$
 \left\langle iu,\int_H \widetilde f(x)\rho(x)iv\,dx\right\rangle
 =\int_{Z_V\backslash D}\mathrm{matrix}(P,f,u,v)(q)\,dq,
$$

where $\widetilde f$ is the level lift. The global quotient integral
formula first introduces the central projection. This projection
vanishes off `levelSet`, so the pointwise comparison and pushforward
under `placeClass` give the local integral. The local integrability
proved above justifies the change of variables.
