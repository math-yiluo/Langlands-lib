# The inflated Tate cochain is a locally constant cocycle

Let $F\subseteq E\subseteq\overline F$ be finite Galois with $U_E$ split, $x$ a
norm-zero cocharacter over $E$, $a$ a normalized 2-cocycle with values in $C_E$
and $b$ an idele lift of $a$.

`tateCochain_mul` shows that $z(\sigma)=$ `tateCochain U E x b` $(\sigma|_E)$
satisfies $z(\sigma\tau)=z(\sigma)\,\sigma z(\tau)$ for
$\sigma,\tau\in\operatorname{Gal}(\overline F/F)$. The norm-zero tensor
cochain is a 1-cocycle of $\operatorname{Gal}(E/F)$ (`Tate.normZeroCocycle`).
Applying the evaluation map `tensorValue` turns its cocycle identity into the
identity for $z$: `tensorValue_normZero` identifies the values,
`tensorValue_rho` the action, and restriction to $E$ is multiplicative.
`tateCocycle` packages $z$ as a cocycle.

`isLocallyConstant_restrictNormal` shows that restriction
$\sigma\mapsto\sigma|_L$ to a finite Galois intermediate field $L$ of
$\overline F/F$ is locally constant. It is continuous for the Krull topology
(`InfiniteGalois.restrictNormalHom_continuous`), and the finite Galois group
is discrete.
