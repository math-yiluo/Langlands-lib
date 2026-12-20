# Continuous sections and their evaluations

Let $X$ present a parabolic $P=MU$. The space `X.Space` is the closed
discrete inducing space of `AdelicSpectralTransformSpaces`. Its vectors
are equivalence classes in a weighted $L^2$ space. Evaluation at a group
element requires a choice of representative with pointwise meaning.

`X.IsSection h v` says that $v$ is continuous on $G(\mathbb A_F)$, is left
invariant by $\Gamma_P=U(\mathbb A_F)M(F)$, and satisfies
$v(zg)=\delta_P^{1/2}(z)v(g)$ for $z$ in the image of the canonical split
component of $M$. Its restriction $(k,[m])\mapsto v(mk)$ must represent
$h$ almost everywhere for `X.measure`. This last requirement uses the
**discrete** space, including residual inducing data. No compact finiteness
is required of $v$.

For a unitary character $\xi$ and a `Realization` $R$,
`X.IsSectionModel ξ R` gives the exact evaluation graph. Its subgroup is
$\Gamma_P$, allowing a presentation as the transported subgroup at another
parabolic. For every $h$ and every function $v$, the pair $(h,\xi v)$
belongs to the graph if and only if `X.IsSection h v`. This tests every
possible evaluated function, since multiplication by $\xi$ is invertible.
The definition also records the split-component law for $f=R.\mathrm{eval}(x)$,

$$
f(zg)=\xi(z)\delta_P^{1/2}(z)f(g).
$$

Here the modulus is evaluated in $P$ before mapping to $G$. The action,
density and injectivity conditions are those of `ProperLevi.Realization`.
`X.RealizedAction ξ Γ` packages an untwisted right action $\rho$, such a
model for $\rho\otimes\xi$, and almost everywhere strong measurability of
the bounded orbits for every measure. The definitions alone do not give
existence.

## Origin

This is an internal comparison of the normalized discrete inducing space
in `InducingParabolic` with the pointwise model in `ProperLevi.Operator`.
In Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.5.1, pp. 1204–1205 (`moeglin-waldspurger-2016-twisted-stabilization-2`,
SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`),
the proper Levi transfer acts on functions with specified character.
Here the function already includes the half modulus, and multiplication
by $\xi$ supplies the additional unitary factor. The full continuous domain
is chosen to accommodate all positive right translations.
