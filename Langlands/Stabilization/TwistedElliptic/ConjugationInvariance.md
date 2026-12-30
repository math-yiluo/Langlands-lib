# Invariance under rational twisted conjugacy

`conjugationInvariance` proves `ConjugationInvarianceStatement` from
`RationalExpansionInputs`. It shows that the choice of rational representative
does not affect any of the three factors
of a rational elliptic term in J.-P. Labesse, *Stable twisted trace formula:
elliptic terms*, Proposition V.1.2. The proof uses only the definitions of
the terms and the comparison results below. It is independent of the rational
expansion identity.

Take $q=x^{-1}p\theta(x)$ with $x$ rational. The isomorphism `stableIso` of
[RationalConjugation](RationalConjugation.md) identifies the stable centralizer of $q$ with that of
$p$ over the base field. Its restriction to the identity components allows
`TorusResolution.ambientClass_card_of_iso` to compare the orders for the two
resolutions used by the given measures. By `CovolumeIso.connected_map` the
connected Tamagawa measures correspond. The [component mass comparison](QuasiTamagawaIso.md) in
`CovolumeIso.quasi_map`, together with existence and uniqueness of quotient
measures for the inclusion of the identity component, now identifies the
measures on the full stable centralizers.

[`CovolumeIso.covolume`](CovolumeIso.md) transports the covolume of the stable centralizer of
$q$ to the prescribed measure at $p$. Uniqueness (`EllipticMeasures.tau_eq`)
gives equality of the two Tamagawa numbers. The rational coset equivalence
in `RationalConjugation.index` gives equality of the indices. Finally
`RationalConjugation.orbital` uses the same measure comparison to transport
the integral by $[a]\mapsto[xa]$, including the zero convention for characters
nontrivial on the adelic stable centralizer. This works for every continuous
circle character trivial on rational points and every complex-valued
function on the adelic group.
