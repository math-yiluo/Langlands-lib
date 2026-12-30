# Removing the positive central translation

The compact set in `SpecialFinitenessStatement` bounds $z\delta$ with $z$ in the positive twisted centre. We construct one compact set bounding $\delta$ for all the special prenorms in question. The argument uses the transporter from Labesse, *Stable twisted trace formula, elliptic terms* (2004), IV.2, and the elementary effect of twisted conjugation on a fixed character.

## The transporter on a cover

Write $K=\overline F$ and $B=K\otimes_F\mathbb A_F$. The transporter identity holds over $B$ in the enlargement. By `Enlargement.local_factors`, on an fppf cover $v$ of $\operatorname{Spec} B$ we can write the transporter as a central factor times the image of a point $g$ of the quasi-split group. The twist fixes the central factor. Cancelling it and using the closed inclusion of the quasi-split group gives
$$
v^*\phi(\delta)=g^{-1}(v^*q)\theta^*(g).
$$
Here $q$ is the constant geometric point over the tensor algebra. This is `local_conj`.

The group isomorphism of the inner form gives a bijective chart on sections of this cover. For injectivity, `CosetChart.chart_injective` regards the cover as a scheme over $K$ and cancels the isomorphism there. For surjectivity we use `CosetChart.chart_surjective`. Write $g=\psi(y)$ and let $p=\psi^{-1}(q\,\phi(1)^{-1})$ in the original geometric group. The compatibility `CosetChart.chart_twist` accounts for the translation by the origin of the chart. Cancelling the chart gives $v^*\delta=y^{-1}(v^*p)\theta(y)$ in `local_original`.

## Fixed characters and the central coordinate

If $\chi$ is a rational character fixed by the twist, evaluation kills the two factors involving $y$. The resulting equality of multiplicative-group points descends along the epimorphic cover. Hence $\chi(\delta)$ agrees with $\chi(p)$ over $B$. The intersection lemma `Elliptic.exists_affineMap_ofId_eq_of_includeRight` shows that this idele comes from $F^\times$. The product formula in `characterLog_rational` gives `fixed_log`. This reasoning needs only the geometric point $p$.

Split regularity gives the projection onto the fixed subspace along the moving image. Its values on fixed characters agree with those of the input by `splitProjection_eval`, and `SplitConorm.fixed_ext` shows that these values determine a fixed vector. The projected logarithm of $\delta$ is consequently zero. For $z\delta$ the projection recovers the logarithm of $z$ itself. Composing the projected logarithm with the continuous section in `Kappa.exists_centreSection` gives a continuous function $Z$ with $Z(z\delta)=z$. The image of the original compact set under $a\mapsto Z(a)^{-1}a$ is the desired compact set.
