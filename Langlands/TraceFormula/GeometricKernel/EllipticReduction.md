# Compact reduction for elliptic selections

Let $H=G(\mathbb A)^1$, $Z$ be the canonical split centre and $\Gamma=G(F)$.
Fix a selection $s$ stable under rational twisted conjugation and missing the
rational points of every proper standard twisted parabolic. For compact
$\Omega\subset G(\mathbb A)$ consider the pairs $x\in H$, $d\in\Gamma\cap s$
for which

$$
z x^{-1}d\theta(x)\in\Omega \quad\text{for some }z\in Z.
$$

`EllipticReduction` supplies one compact set $Y$ in the adelic group and one
finite set $S\subset\Gamma$ such that for every such pair there is a single
$p\in\Gamma$ with $p^{-1}x\in Y$ and $p^{-1}d\theta(p)\in S\cap s$.
In particular $Y$ and $S$ work simultaneously for all tests supported in
$\Omega$, before integrating over $Z$.

## Derivation

`Data.ellipticReduction` specializes the Siegel argument of
`GeometricKernel.ClassFinitenessProof` to the full group. Use the rational
Siegel covering to write $x=py$. Now $y\in H$, the simple roots of its height
are bounded below and the support condition holds at $y$ with the new index
$e=p^{-1}d\theta(p)$. The full-index case of `siegelSupport` gives a common
constant $c>0$ bounding the changes of simple-root values under one step of
the permutation $\sigma$. Retain precisely the root orbits in which some value
is at most $c$. By the parabolic conclusion of `siegelSupport`, $e$ lies in the
corresponding rational parabolic. Since $e\in s$, all orbits must be retained.
Thus `OrbitPairingProof.abs_sub_le_of_sameCycle` bounds every simple-root
value above by $c+\operatorname{ord}(\sigma)c$. This also covers the empty
simple system. The compactness lemma `exists_isCompact_siegel_normOne_bounded`
now supplies $Y$ and `CentralAverageProof.finite_indices` supplies $S$.

`EllipticReduction.representatives` filters $S$ by the selection and the
support condition, then uses `exists_twistedClass_representatives` to remove
repetition. The resulting `OrbitRepresentatives` lists exactly the rational
twisted classes meeting this condition in $s$. It allows the list to be empty.
A class meeting the condition may still contribute zero for a particular test.
