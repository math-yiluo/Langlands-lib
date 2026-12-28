# Generation of the fixed group of an admissible torus

For an `EndoscopicTorus` over a number field, write $T$ for its ambient maximal torus in $G^*$ and $T_{\rm sc}$ for the preimage in the simply connected cover of the derived group. Write $U_{\rm sc}$ for the fixed torus of $T_{\rm sc}$ and $u$ for its map into $G^*$. In Lean this map is `T.j ≫ T.R.r ≫ T.R.t`.

`FixedTorusGenerationStatement` says that for every geometric point $x$ of the full fixed subgroup $T^\theta$ there is a geometric point $y$ of $U_{\rm sc}$ such that $x u(y)^{-1}$ lies in the scheme center of $G^*$. The discrepancy is fixed by $\theta$ since both $x$ and $u(y)$ are fixed. The assertion concerns geometric points. It makes no assertion of surjectivity on number field points.

This is an auxiliary root datum statement for the comparison of the two torus complexes in Labesse, *Stable twisted trace formula: elliptic terms*, §IV.3, p. 518. Its mathematical origin is the simple root description of the adjoint torus. Over an algebraic closure the simple roots of a preserved Borel pair are permuted by the twist. Hence the fixed points in the adjoint torus have one multiplicative coordinate per orbit. The map from the simply connected torus to the adjoint torus is an isogeny, inducing an isomorphism on rational cocharacters and thus also on their invariant subspaces. The image of the fixed torus therefore has the full dimension of the connected fixed adjoint torus. The kernel of passage to the adjoint group is central.

This module states the generation assertion. `AlignmentReduction` proves its implication for resolutions of a given special datum.
