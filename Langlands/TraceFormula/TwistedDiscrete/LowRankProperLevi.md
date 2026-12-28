# Proper inducing Levis in relative semisimple rank at most one

Let $G$ be connected reductive over a number field $F$ with a standard parabolic family. Consider an arbitrary rational parabolic and rational Levi pair $M\xrightarrow{l}P\xrightarrow{p}G$. Properness here means that the image of $M(F)$ under $l\gg p$ in the adelic points is different from the principal subgroup $G(F)$. No choice of standard position for the pair is required.

## Identifying the Levi

In any rank, `exists_proper_standardLevi_iso` gives an isomorphism from a Levi at a proper standard index to $M$. The proof chooses a unipotent radical and applies `StandardParabolicFamily.exists_standardConjugate`. At the full index the standard parabolic map is an isomorphism. Cancelling the inner automorphism and the comparison isomorphism would make $p$ an isomorphism and hence also $l$. The lemma `parabolicLeviRationalImage_eq_of_isIso` rules this out by lifting every rational point through the inverse.

If the simple relative root set has at most one element, a nonempty subset of it would be the whole set. The proper index therefore equals the minimal one. This proves `nonempty_minimalLevi_iso_of_proper`.

## The discrete spectrum

`compactSpace_canonical_of_properLevi` transfers compactness of the norm-one quotient of the minimal Levi along the induced quotient isomorphism. Continuity follows by testing on representatives, where the map comes from the continuous isomorphism of norm-one point groups. `canonicalNormOneQuotientHomeomorph` identifies the resulting compact quotient with the canonical quotient of $M$.

`canonicalTraceClass_of_properLevi` now gives trace class for convolution by each integrable adelic test on the canonical discrete part of $M$. `nonempty_countedSpectrum_of_properLevi` uses the trace-class equivalence of `ResidualTraceClass` to obtain a counted discrete spectrum for each specified smooth relative dimension of $M$, with a single frame for all compact open finite levels. Neither conclusion requires the ambient discrete trace estimate or a height-gradient calculation.

`ProperLeviTraceClass F G` asks for the canonical discrete trace estimate on every rational Levi with proper principal image, allowing all parabolics of the ambient group. `properLeviTraceClass_of_subsingleton` proves this simultaneous estimate in relative semisimple rank at most one by applying the individual estimate at each pair.

The results are derived from standard conjugacy of rational Levi pairs, the norm-one quotient comparison and the compact-quotient trace theorem.
