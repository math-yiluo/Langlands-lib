# Continuity of ambient adelic abelianization

The continuous homomorphism clause of `TorusResolution.Abelianization` in
`AdelicAbelianization` concerns the actual adelic points. The algebraic graph
calculation in `RightTranslationClass` gives a group homomorphism. The result
`exists_continuousAmbientHom` combines that calculation with the neighbourhood
hypothesis `AdelicCoverTorusProductNhdsStatement`. It assumes a pair, the lifted
conjugation statement, the torus fixed point property for this pair, and
`WideCoverTorusStatement` for the algebraic calculation.

## A continuity test

The elementary lemma `continuous_of_comp_of_range_mem_nhds` uses the Baire
category theorem. Let $f:X\to G$ be continuous, with $X$ sigma-compact and
$G$ a Hausdorff Baire topological group. Suppose its image is a neighbourhood
of the identity. For a homomorphism $a:G\to H$ to a topological group, assume
$a\circ f$ is continuous.

Take a countable cover of $X$ by compact sets. Their images are closed and
cover the range of $f$. Since this range has nonempty interior, the Baire
property gives one compact set $K$ in the cover and a point $g$ in the
interior of $f(K)$. For every open neighbourhood $V$ of $a(g)$ the image

$$
 f\bigl(K\setminus(a\circ f)^{-1}(V)\bigr)
$$

is compact, hence closed, and misses $g$. Removing it from $f(K)$ leaves a
neighbourhood of $g$ mapped by $a$ into $V$. This proves continuity at $g$.
Using $a(x)=a(g)^{-1}a(gx)$ gives continuity at the identity, which suffices
for a homomorphism.

## The adelic product map

Use the product of the adelic points of the simply connected cover and the
maximal torus as $X$, with $f$ the product of their maps into $G(\mathbb A_F)$
in that order. The adelic group topologies are locally compact, Hausdorff and
second countable by the affine finite-type hypotheses. In particular the
source is sigma-compact and the target is Baire. Continuity of $f$ follows
from continuity of the maps on affine points and of multiplication. The
neighbourhood hypothesis gives exactly the range condition.

If the graph of $a$ is `HasAmbientAb`, the cover maps to the identity by
`hasAmbientAb_cover`, using the extended cover point, unit torus point and
unit cochain. On the torus, `hasAmbientAb_ambientEdge` identifies $a$ with
`ambientEdge`. Thus $a\circ f$ is `ambientEdge` after the second projection.
This composition is continuous by the definition of the coinduced group
topology. The test proves `continuous_ambientHom` without any assumption of
Hausdorffness on the cohomology group.

The definition `ambientAbHom` chooses the homomorphism from `exists_ambientHom`
and equips it with this continuity proof. Its graph is `HasAmbientAb` by
`hasAmbientAb_iff_ambientAbHom`, so it witnesses `exists_continuousAmbientHom`.
