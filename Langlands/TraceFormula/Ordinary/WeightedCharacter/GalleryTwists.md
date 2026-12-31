# Rank-one factors on the common Levi compact models

`GalleryTwistsStatement` applies to `GalleryModels` for a connected reductive group over a nonarchimedean local field, with a split component of the parameter Levi and the compact subgroup condition `GalleryCompact`. Use a root set $R$ on a Levi space $a$ and a `GalleryArrangement` identifying chambers with vertices via $J$ and real parameters with twist coordinates via $L$.

Fix a base chamber $P$. For each chamber $S$ choose a normalized pair $D_S$ from $J(P)$ to $J(S)$, and put $c_S(p)=D_S.c(Lp)$. At a parameter $x$ where both continuations of every pair are regular, $c_P$ is locally constant. For every choice of representatives of the nonzero restricted root lines oriented outside $P$, these multipliers admit `GalleryFactors` at $x$. Thus each oriented relative quotient is a one-variable analytic germ and their product recovers the relative multiplier, since the relative base multiplier is one near zero.

The assertion specializes `GalleryProductStatement` to the compact group of unitary unramified characters. The rational weight formula in `GalleryModels.WeightFormula` makes the squares descend to this group. Self-composition in `GalleryCompositionStatement` controls the base multiplier. The role of this specialization is to provide the factors for `GalleryHalfStatement` in the comparison of the two normalizations.
