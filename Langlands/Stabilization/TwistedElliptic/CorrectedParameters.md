# Parameters of the additional endoscopic classes

This compares two selections in the corrected elliptic expansions. The ordinary parameter comes from Mœglin–Waldspurger (2016), vol. 2, VII.1.1–2. The special part uses the admissible triples associated with Labesse (2004), IV.3 and V.4. The complementary class construction is the one in `CorrectedEllipticStabilization`.

For any ordinary prenorm $X$ of an elliptic rational point $p$,

$$\mathrm{Covered}(J,X)\quad\Longleftrightarrow\quad
\chi_J(p)\in\mathrm{tripleLabels}(D,J).$$

Indeed `MW.ellipticLabel_eq` evaluates the parameter at this particular prenorm. This also identifies `Sufficient` with coverage of every rational elliptic label. In a lift, the marking supplies that prenorm. Membership then amounts to admitting a special prenorm at the base of some admissible triple, by `MW.mem_tripleLabels_iff`.

## Independence and realization

`Corrected.extraLabel` chooses a lift from the definition of `Additional` and takes its rational parameter in the complement of `tripleLabels`. Suppose `Corrected.Indexing` holds on the representative system in question. When two lifts link to the same class, the uniqueness clause gives equality of the ordinary parameters, hence stable conjugacy of the rational sources. Thus `Indexing.label_eq` computes the chosen label from **every** linked lift. For a linked class this proves equivalence of additional membership and the source label lying in the complement.

`Indexing.realize_omitted` applies the realization clause to an omitted rational point. For each matching character of the resulting resolution it gives a link to an additional class, keeping the restriction equality, bracket match and exact label. The assertion does not require a character to exist in every fibre.

`Measures.hasSum_extraLabel` groups any summable family of additional terms for one endoscopy by these complementary parameters. This preserves each class denominator and the chosen orbital measure. The regrouping alone gives no comparison of the resulting values with the rational orbital integrals.
