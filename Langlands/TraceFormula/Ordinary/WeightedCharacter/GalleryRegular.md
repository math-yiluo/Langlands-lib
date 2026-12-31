# The raw operator ratio on the common regular set

For a normalized pair $D$ of compact pictures as in `GalleryFamily`, let $J$ and $J'$ denote the two unnormalized rational continuations. The set `regular` consists of the real parameters whose unitary twists lie in the regular regions of both chosen presentations. It can depend on the denominators used in those presentations. `GalleryRegularStatement` gives a dense open simultaneous domain for any finite collection from a common source, after any continuous real linear identification of the parameter spaces.

Write $U$ for the completed unitary family, $c$ for the common real multiplier and $\mu=c^2$ for the weight. On `regular`, both scalars are nonzero. The continuous linear maps `raw` and `rawInv` are defined by $c^{-1}U$ and $c U^{-1}$. There they restrict on the dense models to $J$ and $\mu J'$ respectively, and they are mutual inverses on the completions. In particular for regular $p,q$ the ratio is

$$
 J(p)^{-1}J(q) = \frac{c(p)}{c(q)} U(p)^{-1} U(q).
$$

Here $J$ in the displayed formula denotes the extension. The definitions of the maps are total, with no assertion about the raw operators outside `regular`.

This is a consequence of `GalleryOperatorsStatement`, `RealNormalization` and the extension formulas of `GalleryFamilyStatement`. It identifies the raw ratio entering the regular construction of Arthur, *Canonical normalization of weighted characters and a transfer conjecture* (1998), §2, before applying the half shift of the weight.
