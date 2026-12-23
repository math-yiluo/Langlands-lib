# Central transport into the norm-one subgroup

The projection in Arthur, *A stable trace formula I. General expansions
and asymptotic formulae*, §3, pp. 46–47, uses the same norm-one central
points when restricting the inducing character and translating the
ambient test. The following argument for preservation of height zero
uses the invariant probability measure on the source quotient.

Let $Z$ be a topological group, $\Gamma$ a subgroup and $dq$ a
right-invariant Borel probability measure on $\Gamma\backslash Z$.
`log_zero` proves that every continuous homomorphism $p$ from $Z$ to
$(\mathbb R,+)$ vanishing on $\Gamma$ vanishes on $Z$. Indeed $p$ descends
to a continuous function on the quotient. Its arctangent is bounded and
integrable. If $p(g)>0$, right translation by $g$ strictly increases the
arctangent at every point. Invariance gives integral zero for the
positive difference, forcing it to vanish almost everywhere, which is
impossible for a probability measure. Applying the resulting upper
bound also to $g^{-1}$ proves vanishing.

For a continuous homomorphism $\varphi$ into an adelic central subgroup,
assume $\varphi(\Gamma)$ consists of principal points. Each rational
character gives a continuous additive logarithm after evaluation on
$\varphi$. The product formula makes it zero on $\Gamma$, so `norm_one`
shows that the full image has height zero. `toKernel` is the resulting
homomorphism to the central subgroup inside the actual norm-one group.
It is continuous, recovers $\varphi$ under inclusion, and takes $\Gamma$
into the principal subgroup of the target kernel. No integrability of
the logarithms themselves is assumed.
