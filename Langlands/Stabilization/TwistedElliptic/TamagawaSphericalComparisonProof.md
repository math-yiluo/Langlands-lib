# Restricting the comparison to powers in one Hecke corner

`sphericalComparisonReduction` proves `SphericalComparisonReductionStatement`.
This is the operator specialization in the [local and global
comparison](TamagawaSphericalComparison.md) inspired by the variation of
the spherical factor in Kottwitz, *Tamagawa numbers*, §4. Both the local
moment condition and the global trace identity are hypotheses.

## Powers on one fundamental domain

Write \(R\) for the local action and \(T\) for the family of global tests
on the domain with its restricted gauge measure. For \(b\) of local
\(L^1\)-norm at most one set \(p=b^*b\) in the corner. Multiplicativity
and compatibility with the involution give
\[
H=R(p)=R(b)^*R(b).
\]
Thus \(H\) is self-adjoint and its quadratic form on \(x\) equals
\(\|R(b)x\|^2\). The adjoint preserves the operator norm, so the norm
bound on \(R(b)\) makes \(H\) a contraction.

The base operator \(T(1)\) is trace class by the hypothesis at the
corner unit. The two product identities give
\[
T(1)H=T(1p)=T(p1)=HT(1).
\]
Induction using \(T(cd)=T(c)R(d)\) gives \(T(1)H^k=T(p^k)\).
At \(k=0\) the left hand side uses the identity operator and the right
hand side uses the corner unit. The equality holds even if \(R(1)\)
projects onto a proper subspace. `GaugeLevel.HasCornerTrace.powers`
now uses the global function \(g(p^k)\) and its given kernel, identity
value and trace formula for every \(k\).

## Common variation

Reductivity of the gauge group gives the required affineness. The set of
finite places admitting the local data meets the cofinite set where
the global comparison holds. Choose such a place and take the Haar
measure, compact open subgroup \(K\), and element \(b\) given there.
The normalization \(\nu(K)=1\) permits application of the comparison
with exactly this corner. Apply the preceding calculation on each domain.
The two resulting families use the same
\(m_k=\operatorname{Re}(p^k(1))\) and the same remainder \(r(p^k)\).
The Laurent moment property of \(m\) comes from the chosen \(b\).
The two gauge measures and their volume coefficients remain separate.
