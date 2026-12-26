# Orbit sums descend to the coinvariant torus and to the fixed torus

Two descent facts and the matching injectivities, all over $\bar F$.

## The norm map

`T.norm : T → T_θ` is an fppf quotient by the image of `T.image`, and
`T.difference` says that `T.R.v ≫ T.image` is $x \mapsto x\,\theta(x)^{-1}$.

* `norm_geom_quotient`: the base-changed norm map is an fppf quotient by the base
  change of that image (`RelativeRoot.IsFppfQuotient.baseChange`).
* `norm_comp_injective`: pulling characters back along the norm map is injective
  (`FppfQuotientComparison.hom_ext`).
* `image_comp_eq_zero`: a twist-invariant character of $T_{\bar F}$ vanishes on the
  image of $1-\theta$. Checked after the fppf quotient `T.R.v`, on the universal
  point, with `difference_geom`.
* `exists_norm_factor`: a character $\chi$ of $T_{\bar F}$ with $\chi\circ\theta=\chi$
  factors through the norm map. It kills the kernel of the norm map, since that kernel
  is the image of $1-\theta$ (`kernel_range_baseChange`,
  `SubgroupFunctor.range_baseChangeHom`). Then it descends
  (`characterLattice.exists_comp_eq_iff_kills_kernel`). Quasi-compactness of the norm
  map holds because both geometric tori are split, hence affine
  (`quasiCompact_norm_geom`).
* `twist_norm`: `T.twistT.hom ≫ T.norm = T.norm`, since $x\,\theta(x)^{-1}$ lies in
  the kernel of the norm map.

## The fixed torus

`T.j : U → T_{\rm sc}` is a closed immersion, and its points are the fixed points of
`T.twistSc` (`T.fixedSc`).

* `j_twist`: `T.j ≫ T.twistSc.hom = T.j`.
* `j_comp_injective`: composing cocharacters with `j` is injective (a closed
  immersion stays one after base change).
* `exists_j_factor`: a cocharacter of $T_{{\rm sc},\bar F}$ fixed by the twist factors
  through $U_{\bar F}$. Its points satisfy `fixedSc` after `baseChangePointsEquiv`,
  and `exists_lift_of_range_le` lifts it.
