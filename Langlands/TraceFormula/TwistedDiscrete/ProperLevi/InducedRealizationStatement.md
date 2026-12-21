# Realization of the discrete inducing representation at zero

For each presented inducing parabolic $X$, the statement asks first that
every square-integrable inducing form $v$ define a section for some vector
of `X.Space`, and that this Hilbert space admit an `X.IsRightAction` $\rho$.
In particular the action at parameter zero is isometric, has continuous
orbits and represents $g\mapsto v(gy)$ on every such form. This includes
noncuspidal discrete inducing data.

For **any** such action and any continuous circle-valued character $\xi$
trivial on $\Gamma=U(\mathbb A_F)M(F)$, the next assertion gives a
`Realization` for `characterTwist ρ ξ` with the graph of
`InducingParabolic.IsSectionModel`. It permits an equal presentation of
$\Gamma$. The graph identifies the dense invariant domain with the
continuous normalized sections representing vectors in the discrete
space. Evaluation gives $\xi(g)v(g)$, so the formula

$$
\xi(gy)v(gy)=\xi(g)\xi(y)v(gy)
$$

explains the scalar in the action. The split transformation law includes
both the half modulus and $\xi$. The twisted action preserves norms and
has continuous orbits. The bounded operators have almost everywhere
strongly measurable orbits for every measure on the adelic group, as
needed in `ProperTerms`. The trivial character recovers the model at zero.

## Origin

This is a derived formulation of the action on discrete inducing data for
the proper Levi transfer in Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, X.5.1, pp. 1204–1205
(`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).
J. Arthur, *An introduction to the trace formula*, §7, pp. 32–35
(PDF pp. 44–47, `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`,
SHA-256 `88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`),
uses the half modulus in the action over $\mathbb Q$. Here it is absorbed
into the inducing form. The number-field space and weighted measure are
exactly those of `AdelicSpectralTransformSpaces`. The full continuous
section graph and the quantification over actions express compatibility
with this realization. This module states the result without proving it.
