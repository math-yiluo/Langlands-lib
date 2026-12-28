# Bijectivity on Galois coinvariants

For a finite Galois splitting field $L$ inside $\overline F$, put
$G_L=\operatorname{Gal}(L/F)$, $X_L=X_*(U_L)$ and $M_L=C_L\otimes X_L$,
where $C_L$ is the idele class group. Use additive notation for the
coefficients, including `Classes U`. The proof uses two finite-level facts.

* `finiteTensor`, applied with `fundamentalTate` and the finite free
  lattice $X_L$, identifies the torsion subgroup of $(X_L)_{G_L}$ with
  $H^1(G_L,M_L)$. Its formula sends the class of $x$ of norm zero to
  the class of the norm-zero tensor cocycle $z_{a,x}$ for a representative
  $a$ of the normalized fundamental class. Such an $x$ has torsion image
  because $|G_L|[x]=[\sum_g gx]=0$ (`mk_mem_torsion`). If $z_{a,x}$ is
  a coboundary, injectivity gives $[x]=0$
  (`mk_eq_zero_of_normZeroCochain_eq`).
* By `tensorValue_injective` and `levelClass_mem_range_tensorValue` in
  `LevelTensor`, evaluation $j_L:M_L\to C(U)$ is injective and every class
  represented by a point at level $L$ lies in its range. Here $C(U)$
  denotes `Classes U`. By `exists_levelClass_finset` one may enlarge a
  prescribed finite Galois field to represent any finite set of such
  adelic classes simultaneously.

## Trivial kernel

Suppose `tateMap` sends $\nu$ to the trivial class. Write $\nu$ as the
extension of $x_0$ at a splitting field $L_0$. Its norm is zero by
anisotropy. The cohomology relation to the trivial cocycle gives
$m\in C(U)$ with
$$
j_{L_0} z_{a_0,x_0}(\sigma|_{L_0})=m-\sigma m.
$$
Enlarge to $L$ so that $m=j_L(w)$. Transport $z_{a_0,x_0}$ to $M_L$
by inflation and extension of both tensor factors. By `tensorValue_tower`
and equivariance, its value at $g=\sigma|_L$ evaluates to
$j_L(g(-w)-(-w))$. Every $g$ lifts to such a $\sigma$, so injectivity
of $j_L$ identifies this transported cocycle with the coboundary of $-w$.

By `normZeroCochain_tower` the transported cocycle minus $z_{a,x}$ is
the coboundary of some $v$, with $x$ the extension of $x_0$ to $L$.
Thus $z_{a,x}$ is the coboundary of $-w-v$. Finite injectivity kills
$[x]$. Extending to $\overline F$ and taking absolute coinvariants
factors through $(X_L)_{G_L}$ because every $g$ lifts and extension is
equivariant (`coinvariant_towerExtension_eq_zero`). This proves
`mk_eq_zero_of_tateMap_eq_one`.

## Surjectivity

Take a locally constant cocycle $z$ representing a class in `First U`.
Local constancy gives a finite Galois field $L_1$ such that $z$ is
right invariant under its fixing subgroup. Thus $z(\sigma)$ depends only
on $\sigma|_{L_1}$ (`eq_of_restrictNormalHom_eq`) and has finite range.
Choose $L$ containing $L_1$ and a splitting field, large enough to represent
the whole range. Choose lifts $s(g)$ of elements of $G_L$ and take
$w(g)\in M_L$ with $j_L(w(g))=z(s(g))$.

The values of $z$ at $s(gh)$ and $s(g)s(h)$ coincide by restriction
to $L_1$. Equivariance and injectivity of $j_L$ now give the cocycle
identity for $w$. Finite surjectivity gives a torsion coinvariant
mapping to $[w]$. For a representative $x$, the formula of `finiteTensor`
gives zero norm and $[z_{a,x}]=[w]$. Evaluating the coboundary for
their difference proves that the Tate cocycle represents $[z]$
(`lcClass_tateCocycle_eq_of_sub`). Extending $x$ to $\overline F$
gives the preimage in `exists_tateMap_eq`.

## The normalized equivalence

Additivity and Galois invariance of `tateMap` induce `tateHom` by the
universal property of coinvariants. The two arguments above prove
injectivity and surjectivity. `tate` combines the resulting equivalence
with `finite_quot`. Its graph on representatives is `TateImage` by
`tateImage_iff`. Any equivalence with that graph agrees with it on all
cocharacter classes, which exhaust the quotient.
