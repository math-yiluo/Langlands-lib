# The geometric conditions on an endoscopic torus model

`EndoscopicTorusGeometricStatement` asserts that for every field $F$, every
quasi-split chart `L` over $F$ (a quasi-split group $G^*$ with an automorphism
$\theta^*$ preserving a splitting over $\bar F$) and every endoscopic torus model
`Y : EndoscopicTorus L`, the proposition `Y.Geometric` holds. The statement is the
second clause of `EndoscopicPairStatement` in `EndoscopicPair`, stated on its own and
over an arbitrary field instead of a number field.

## What is asserted

Write $T$ for the maximal torus `Y.R.T` with inclusion $t\colon T\to G^*$, $\theta_T$
for the automorphism `Y.twistT` of $T$ that restricts $\theta^*$, $v\colon T\to V$ for the
quotient of the torus resolution `Y.R`, $\iota\colon V\to T$ for `Y.image` and
$N\colon T\to T_{\theta^*}$ for the coinvariant quotient `Y.norm`. All points are
geometric points, with coefficients in the algebraic closure $\bar F$ =
`AlgebraicClosure F`, except in condition 4.
`Y.Geometric` is the conjunction of:

1. the map $t$ on geometric points (`Y.incl`) is injective;
2. every central geometric point of $G^*$ (`IsCentralPoint`) lies in $t(T(\bar F))$;
3. $t\circ\theta_T = \theta^*\circ t$ on geometric points;
4. `Y.R.GeometricExact`: for every algebraically closed field $K$ over $F$, the map
   $T(K)\to V(K)$ is surjective and its kernel consists of the points whose image in
   $G^*(K)$ lies in the subgroup `Y.R.S` (the field `toral` identifies it with the
   fixed group `Y.i`);
5. the conorm $N\colon T(\bar F)\to T_{\theta^*}(\bar F)$ (`Y.conorm`) is surjective;
6. the kernel of the conorm is the image of $\iota$ on geometric points;
7. $\iota(v(x)) = x\,\theta_T(x)^{-1}$ for every geometric point $x$ of $T$.

## Provenance

The statement is derived. Labesse, *Stable twisted trace formula: elliptic terms*
(2004), uses these facts without separate statement in §IV.1 (pp. 509–510), where the
complex of tori $[T_{\rm sc}\to V]$ with $V=T/S$ is introduced, and in §IV.3
(pp. 516–519), where the coinvariant torus $T_{\theta^*}$ and the map
$t\theta^*\mapsto$ image of $t$ in $T_{\theta^*}$ are used. In the Library each
condition is a consequence of the data recorded in `EndoscopicTorus`: $t$ is a closed
immersion (a maximal torus is a closed subgroup), the centre of a connected reductive
group lies in every maximal torus, the field `restricts` gives the compatibility of
the twists, both quotient maps are fppf quotients (surjective and locally of finite
presentation) between tori, which are affine, so that points with coefficients in an
algebraically closed field lift, and the field `difference` gives the factorization of
$x\mapsto x\,\theta_T(x)^{-1}$ through $V$.
