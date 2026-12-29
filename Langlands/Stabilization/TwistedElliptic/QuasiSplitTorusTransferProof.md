# Transfer of a maximal torus to the quasi-split inner form

`quasiSplitTorusTransfer` proves `QuasiSplitTorusTransferStatement` over a
field $F$ of characteristic zero. This is the inner-twist case of Kottwitz,
*Rational conjugacy classes in reductive groups* (1982), Corollary 2.2.
The argument uses Steinberg rationality in the simply connected group
covering the derived group. The geometric point and finite-kernel arguments
are detailed in `TorusTransferRegular`.

## Rationalizing a power

Let $H$ be quasi-split and write $p=d\circ\pi:C\to H$ for the composite of
the simply connected cover of the derived group with the derived inclusion.
`exists_fixed_power` chooses $N>0$ from `stable_decomposition`. For every
$w\in H(\bar F)$ whose conjugacy class is Galois-stable, we have
$$
w^N=z(a)p(y)
$$
with $z(a)$ central and fixed by Galois, and $y\in C(\bar F)$ having
Galois-stable conjugacy class.

Suppose $\operatorname{Cent}_{H_{\bar F}}(w^N)$ lies in a maximal torus
$J$ over $\bar F$. Every point centralizing $y$ maps to a point centralizing
$p(y)$ and hence $w^N$. This calculation in `pullback_centralizer` holds
on all test schemes. The derived subgroup and its simply connected cover
commute with extension to $\bar F$, so `derivedCoverMaximalTorusComap`
identifies $p^{-1}(J)$ with a maximal torus of $C_{\bar F}$. This gives
the centralizer bound for $y$.

The derived group is quasi-split by intersection with a rational geometric
Borel. Quasi-splitness lifts along the central isogeny $\pi$ by
`centralIsogenyQuasiSplitLift`. Applying `fixed_conjugate` to $C$ gives
$v$ with $vyv^{-1}$ fixed by Galois. In `descend_fixed`, centrality gives
$$
p(v)w^Np(v)^{-1}=z(a)p(vyv^{-1}),
$$
so the left hand side is fixed by Galois as well.

## Recovering the embedding

Write $t:T\to G$ for the given maximal torus and $\psi:G_{\bar F}\to
H_{\bar F}$ for the inner twist. Choose $r\in t(T(F))$ with $r^N$ strongly
regular, using `exists_rationalPoint_pow_stronglyRegular` with the identity
torus isomorphism. The point $w=\psi(r)$ satisfies
$w=u_\sigma\sigma(w)u_\sigma^{-1}$. In particular its class is Galois-stable.
`centralizer_map` transports the centralizer bound for $r^N$ to the bound
for $w^N$ in $J=\psi(t(T_{\bar F}))$. Thus some $x\in H(\bar F)$ makes
$xw^Nx^{-1}$ fixed by Galois.

For each $\sigma$, the two equations
$$
 w^N=u_\sigma\sigma(w^N)u_\sigma^{-1},\qquad
 xw^Nx^{-1}=\sigma(x)\sigma(w^N)\sigma(x)^{-1}
$$
show that $u_\sigma\sigma(x)^{-1}x$ centralizes $w^N$
(`commute_discrepancy`). Evaluating the centralizer bound on the base
point yields $s\in T(\bar F)$ with
$u_\sigma\sigma(x)^{-1}x=\psi(t(s))$. Hence
$$
xu_\sigma\sigma(x)^{-1}=x\psi(t(s))x^{-1}.
$$
Only the given descent identity for $\psi$ enters this calculation.
