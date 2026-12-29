# Existence of prenorms of rational quasi-semisimple points

The argument for Proposition III.3.4 of Labesse, *Stable twisted trace
formula, elliptic terms* (2004), p. 501, uses a rational maximal torus
occurring in a geometric Borel pair preserved by the twisted element
(Lemma II.1.1, p. 483). `prenormExistence` uses the
invariant cocharacter supplied by `invariantBorelExistence` and the
torus transfer proved in `quasiSplitTorusTransfer`. The latter uses
Steinberg rationality on the simply connected cover of the derived group
of the quasi-split target. It applies here to the whole ambient group
once the rational torus has been chosen.

## Choosing a rational torus

Let \(a=\operatorname{Ad}(p\theta)\) and \(C=G^a\). In characteristic zero
the closed affine group \(C\) is smooth. Choose a maximal torus \(R\) of
\(C\) over the ground field and extend it to a maximal torus \(T\) of
\(G\) over that field. `maximalTorusBaseChangeForward` preserves both
maximality assertions over the algebraic closure.

Quasi-semisimplicity gives a geometric Borel pair \((B,U)\) preserved by
\(a\). The equalities of subgroup images give actual automorphisms of
\(B\) and \(U\) by `preserves_iso`. Choose an invariant cocharacter
\(\lambda\) with centralizer \(U\) from the invariant Borel direction.
It factors through \(C\) because the fixed subgroup commutes with base
change. `conjugate_cochar` puts this cocharacter into \(R\) by an element
of \(C\) over the algebraic closure. Indeed its image lies in a maximal
split torus, which is maximal over the algebraic closure, and
`maximalTorusConjugacy_in_identity` applies even to disconnected groups.

In `adapt_pair` the corresponding inner automorphism \(e\) of \(G\)
commutes with \(a\). The new cocharacter \(e\lambda\) factors through
\(T\), so \(T\) centralizes it. The centralizer is \(e(U)\).
Maximality gives \(T=e(U)\) over the algebraic closure, and the pair
\((e(B),T)\) is preserved. This proves `exists_preserved_torus` without
assuming commutativity of the centralizer of \(p\theta\).

## Constructing the pair

Write \(\psi\) for the geometric group isomorphism of the inner twisting.
Torus transfer gives \(x\) for which every value of
\(a_\sigma=xu_\sigma\sigma(x)^{-1}\) lies in
\((\operatorname{Int}(x)\circ\psi)(T)\). The formula on geometric
points is `transported_point`. By `RationalQuasiSemisimple.intertwine`,
the isomorphism \(\operatorname{Int}(x)\circ\psi\) carries the preserved
pair to one preserved by the translated point \(q\theta^*\). Hence its
torus lies in \(J_q\) by definition. The translated cochain is locally
constant and has the original central defect. Rationality of \(p\)
gives the descent equation by `twistedInnerForm_forall`. These facts
define the required \(L\)-pair. The same \(x\) witnesses both equalities
in `LPair.IsPrenorm`.
