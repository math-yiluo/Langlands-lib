# Forgetting the pointwise marking

Fix the matrix pairing $P$, common splitting level, local maps, ambient marking and normal section used in [CharacterSection](CharacterSection.md). Write $D_\chi$ for `characterDatum` on `localCharacters`, $S$ for the image of `mark`, $T$ for the image of `fullMark`, and $\widehat G$ for `B.dual`. The set `characterFibre` at $\psi$ consists of the $\chi$ for which $D_\chi$ and $D_\psi$ are equivalent as global data, with the marking forgotten.

The distinction between equivalence of data and equivalence with a prescribed marking arises in Kottwitz–Shelstad (1999), §§2.1 and 7.1–7.2, and in comparing the pairs of Labesse (2004), IV.3.1–2. The following bound is a consequence of the matrix formulation, not a count of the pairs in those sources.

* `characterDatum_structure` gives reductivity of the translated dual group and the equality of its centralizer of $S$ with $S$, by `translatedH_reductive` and `translated_centralizer`. Hence $S$ is a maximal matrix torus in each of these groups.
* `equivalent_iff_normalizer` and `characterDatum_equivalent_iff` show that an equivalence can be chosen in the normalizer of $S$. The original equivalence $x$ conjugates the dual groups by its equality on extensions. Thus $xSx^{-1}$ and $S$ are maximal tori in the target dual group. This group is algebraic and connected, so `matrixMaximalTorusConjugacy` supplies a target dual element $y$ conjugating the former to the latter. Left multiplication by $y$ preserves equivalence.
* `normalizes_fullMark` uses $T=Z_{\widehat G}(S)$ to see that the adjusted transporter normalizes $T$. The set of ambient Weyl classes $N_{\widehat G}(T)/T$ is finite by `TorusNormalizer.finite`, applied to the torus chart from the cocharacter basis and the self-centralizer property in the ambient dual model.
* If transporters $x,y$ into $D_\psi$ give the same coset, then $x^{-1}y\in T$. Hence the induced equivalence of the two sources fixes $S$ pointwise. `characterDatum_marked_iff` identifies their characters. This proves `character_eq_of_coset_eq` and makes any choice of adjusted transporters injective on the fibre after taking cosets.

Consequently `characterFibre_bound` gives finiteness and

$$\#\{\chi : D_\chi\simeq D_\psi\}\le |N_{\widehat G}(T)/T|.$$

This uses a single reference pairing and only its translated data. It asserts neither that every ambient Weyl class is realized by such an equivalence nor that every elliptic datum is one of these translations.
