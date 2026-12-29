# Tensor-valued points and cocycles on an extended cover

Fix a field $k$, a $k$-algebra $A$, a group scheme $G$ over $k$, and an extension field $L/k$. Write $U_L$ for the pullback of $\operatorname{Spec} L$ to $\operatorname{Spec} A$. In the namespace `Adelic.GaloisCover`, `points` gives a group isomorphism

$$
 G_A(U_L) \simeq G(L\otimes_k A).
$$

It uses the adjunction for base change of the group, then precomposition with the affine pullback isomorphism `testIso`. For a $k$-embedding $e:L\to K$, `testIso_natural` compares the two maps from the tensor spectrum to the pullback by composing with both projections. They induce $x\mapsto e(x)\otimes 1$ and $a\mapsto 1\otimes a$. Thus restriction of sections agrees with the map induced by $e\otimes 1$ (`points_natural`). In particular `points_translate` identifies translation on the cover with conjugation on the first factor.

For a scheme cocycle $\xi$ on $\operatorname{Spec} L$ over $k$ and two $K$-points of that cover, `points_baseChange` identifies the value of the pulled back cocycle with the image of the value of $\xi$ under $K\to K\otimes_k A$. Indeed, after the adjunction the two maps to the cover are composed with the first projection. Naturality of $\xi$ then gives the formula.

When $L/k$ is finite Galois, let $m$ be a crossed cocycle with values in $G(L\otimes_k A)$ for the action just described. The definition `tensorCocycle` transports $m$ through the inverse of `points` and applies `ofValues` from `CriterionGaloisCover`. On a point induced by $e$ and its translate by $\sigma$, the resulting scheme cocycle has value $(e\otimes 1)_*m_\sigma$ by `tensorCocycle_apply`.

These comparisons derive from the affine pullback formula and the finite Galois cover construction. They allow the use of scheme cocycles for the adelic degree-one comparison in the obstruction argument of Labesse, *Stable twisted trace formula, elliptic terms* (2004), §IV.2, pp. 513–515, by taking $A$ to be the adele ring.
