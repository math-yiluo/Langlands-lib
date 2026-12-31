# Rank-one product for relative multipliers

Take real analytic chamber multipliers $c_S$ satisfying `GalleryScalars` on the real dual of a Levi space $a$ for a root set $R$. Thus their nonzero loci are dense, their squares descend to the parameter quotient, and adjacent pairs satisfy the wall identity. Assume the quotient is a continuous open surjection to a compact topological group, carrying translations to right translations.

Choose a base chamber $P$ and a set $A$ of representatives of the nonzero restricted root lines, oriented outside $P$ as in `GalleryIndex`. At a common nonzero point $x$, put $b_S(d)=c_S(x+d)/c_S(x)$. Write $r_a$ for the restriction of $r$ to $a$ in the inner product model.

`GalleryProductStatement` gives factors $C_r$ satisfying `GalleryFactors`. For each $r\in A$, $C_r$ is real analytic at zero with value one. At any adjacent step $S\to T$ losing $r$, its pullback $C_r(d(r_a))$ equals $b_S(d)/b_T(d)$ near zero. On one neighborhood of zero for all chambers,
$$
b_S(d)=b_P(d)\prod_{r\in A\cap S} C_r(d(r_a)).
$$
The factor $b_P$ allows an arbitrary common scalar dependence on the parameter.

This is a local factorization for use in the comparison of normalizations. The one-variable germs come from restricting the relative quotients to transverse lines. `GalleryScalarStatement` compares different crossings, and the product follows by propagation along adjacent chambers.
