# The limit in weight coordinates

This module derives a form of the outside chamber limit in Arthur, *A stable
trace formula I*, §3, (3.7)–(3.8) that uses the distinct weights themselves.
As in `Satake.distinct`, assume that these are the image $W$ of a reference
chamber $P$ under $\beta\mapsto k_\beta\operatorname{pr}_a\beta$ with
$k_\beta>0$.

`Chamber.activeWeights W L` consists of $w\in W$ orthogonal to $L$.
`Chamber.weightFamily` selects $f_w$ for weights in the scaled image of the
chamber $Q$ in the subsystem and its reflection otherwise. It takes the product
of the resulting normalizing ratios on the active weights at
$\langle w,x\rangle+\Lambda(w)/2$, multiplied by the inverse of the product at
$\langle w,x\rangle$.

`scaledRoot_mem_image` shows that on the subsystem image the sign test against
the chamber point is equivalent to membership in the image of $Q$.
`value_weight` therefore replaces the sign filter in `value_image` by this
membership test. `weightFamily_eq` applies the result before and after the
half shift on any injective set of representatives, using `image_active` for
the Levi restriction.

`Satake.weight_limit` chooses representatives and rewrites each term of the
chamber sum. `PartialL.rescale_line` transports regularity of the active
weights to the root coordinates needed in `Satake.distinct_limit`. The
conclusion has no reference to the choice of representatives. It assumes
finite order of the partial products and uses reflection for opposite factors.
