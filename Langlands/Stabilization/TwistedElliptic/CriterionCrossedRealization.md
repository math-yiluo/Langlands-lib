# Crossed cocycles over the geometric adeles

`Adelic.crossedRealization` proves `Adelic.CrossedRealizationStatement`. Let $G$ be a simply connected semisimple group over a number field $F$, and put $B=\overline F\otimes_F\mathbb A_F$. Suppose $m$ is a locally constant function from the absolute Galois group to $G(B)$ satisfying

$$m_{\sigma\tau}=m_\sigma\,\sigma(m_\tau).$$

Here Galois acts on the first tensor factor. There exists a **single** $v\in G(B)$ such that $v m_\sigma\sigma(v)^{-1}$ lies in the image of $G(\overline F)$ for all $\sigma$. This is the case of trivial defect in the change of base point used for Labesse, *Stable twisted trace formula, elliptic terms* (2004), §IV.2, pp. 513–515.

## A common field for arguments and coefficients

`factor_cochain` works for an arbitrary Galois extension $K/k$, a $k$-algebra $A$ and an affine group of finite type over $k$. It does not require the crossed equation. A locally constant function on the compact Galois group has finite image. By `Elliptic.exists_levelMap_eq` in `FirstObstructionHasse`, each value comes from $G(D\otimes_k A)$ for some finite Galois subextension $D$. The image of the map on points grows under inclusion of the coefficient field by functoriality of tensor products. An upper bound for the finite set of such fields therefore works for all coefficients.

By `GaloisCohomology.Local.exists_finiteGalois_rightInvariant` a second finite Galois subextension controls the argument. Take the compositum $E$ of these two fields. For each automorphism of $E$ over $k$, extend it to $K$ and choose a point over $E\otimes_k A$ mapping to the corresponding value. The original function is invariant under right multiplication by the fixing subgroup of $E$, so inflation of these chosen values recovers the function everywhere.

## Descent of the crossed equation

In `crossed_of_inflation` lift two automorphisms of $E$ to automorphisms of $K$. The equation on the lifts verifies the equation over $E$ after applying the coefficient inclusion, since `Elliptic.affineMap_levelMap_conjugate` intertwines the two actions. The inclusion of tensor rings is injective by flatness over the field, and so is the map on points by affineness. This proves the equation over $E$.

For the number field assertion, the group is affine and smooth by connected reductivity. Apply the factorization and descent just proved with $K=\overline F$ and $A=\mathbb A_F$, then apply `Adelic.finite_diagonal` from `CriterionFiniteRealization` and substitute the inflation formula.
