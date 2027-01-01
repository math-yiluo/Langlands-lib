# Selecting complete fibres of the ordinary parameter

In the passage from V.2.1 to V.3.2 of Labesse (2004), the natural selection is a set $C$ of parameters in the sense of Mœglin–Waldspurger (2016), vol. 2, VII.1.1–2. A choice of $C$ selects every term above each of its labels. In particular it cannot discard some of the characters over a selected label.

`MW.specialLabels` consists of the parameters of elliptic special models. On rational elliptic points, membership is equivalent to admitting a special prenorm, using `SpecialMeasureStatement` to equip the endpoint with a model. Ellipticity follows from the witness. `MW.tripleLabels` is the subset represented by elliptic admissible triples as in the reindexing of IV.3. At a rational point this amounts to admitting the special endpoint of such a triple. The subset inclusion uses the ellipticity field of the triple. Neither definition depends on the test function.

## Three sums over a selection

The common value in all three `HasSum` assertions is

$$\sum_{t\in C}\operatorname{normalizedValue}(t),$$

where each rational fibre is divided by $\tau(G)/d(L)$ so that the outer coefficient is $\tau(L)$.

* `hasSum_rationalOn` uses the individual terms on the selected rational representatives, each divided by the same factor. It holds for any $C$.
* `hasSum_stableOn` uses the selected stable representatives and the character blocks of V.2.1, assuming the sign and orbital Poisson formulas. Stable representatives inject into the labels, and a label outside their image has empty rational fibre. The value on their image is `normalizedValue_eq_characterBlock`.
* `hasSum_pairsOn` uses individual pairs and their actual pair denominators when $C$ is contained in `specialLabels`. It also assumes the special measure and special comparison statements. `pairExpansionFiniteSupport` gives summability on the representative system. `normalizedValue_eq_pairValue` then identifies the sum on each selected fibre.

For the rational and pair series the proof first restricts the summable family to the inverse image of $C$ and then groups by labels in $C$. Forgetting the membership proof gives an equivalence of each fibre of the restricted map with the entire original fibre over that label. In particular one can select `tripleLabels` for the pairs and retain **all** other labels, even special ones without triples, in the rational or stable sum.
