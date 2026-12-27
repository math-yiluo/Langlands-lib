# Equivalence at a geometric marking

Fix a twisted matrix group and an ambient cocycle. This module gives a
section test for equivalence of `EndoscopicDatum` in the sense of
Kottwitz–Shelstad, §2.1, pp. 17–18. It reduces comparison with Labesse,
Definition IV.3.1, pp. 517–518, to a statement for one isomorphism of
geometric tori at a time. There is no assumption that the two markings
use the same section or that the isomorphism is rational.

## Matrix test

Write $U,V$ for the data, $j_U,j_V$ for their marked embeddings and
$c_U,c_V$ for the matrix coordinates of the splittings selected by
`MatrixSection.ofDatum`. For a geometric torus isomorphism $e$,
`SectionMatch` asks for $x\in\widehat G$ satisfying

\[
 xj_U(e^*t)x^{-1}=j_V(t),\qquad
 x\tilde s_Ux^{-1}\in Z(\widehat G)\tilde s_V,\qquad
 x^{-1}c_V(w)x c_U(w)^{-1}\in\widehat H_U
\]

for every dual torus point $t$ and every $w\in W$. The last group is the
connected dual centralizer. By `MatrixSection.Conjugates.extension_iff`,
once the twisted elements agree up to the centre, the condition on the
lifts is equivalent to conjugacy of the full extensions by $x$. This proves
`sectionMatch_iff` and explains why choosing splittings works.

`equivalent_iff_sectionMatch` shows that existence of such an $e$ is
precisely equivalence of the two matrix data. Indeed, any equivalence
conjugates the kernels over the identity of $W$. By `adjust`, left
multiplication by a target dual group element then aligns the marked
embeddings for some $e$. The target dual group acts by automorphisms and
centralizes the target twisted element, so the adjusted matrix still gives
an equivalence. The converse follows by forgetting the marking.

## Comparison with geometric transport

`markPoints e` is the induced map on geometric points. Labesse's
character-preserving transport `Carries` includes `MatchesRoots`, hence
its map arises from such an $e$. This yields `equivalent_iff_points`.
`CharacterComparison` is the additional hypothesis that for each $e$,
preservation of the character by transport along `markPoints e` is
equivalent to the matrix test above. The module does not prove this
hypothesis. Under it, `equivalent` compares the two unmarked relations by
quantifying over $e$.

For a self-comparison the same hypothesis gives `Transports`. In one
direction the matrix test produces a matrix automorphism. In the other,
a normalizer of the marked torus induces some $e$ by `aligns_iff_range`.
In both cases the inverse appears in `Paired` because dual pullback is
contravariant. Combining `transports` with `cartan` in the formula for the
outer index gives `outerIndex`.
