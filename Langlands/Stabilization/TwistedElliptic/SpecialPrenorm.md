# The special prenorm theorem

`SpecialPrenormStatement` states Labesse, *Stable twisted trace formula:
elliptic terms* (2004), Theorem III.4.9, p. 509, and the independence of
the special pair in Lemma III.4.4, p. 504. It covers quasi-semisimple
points over characteristic-zero fields, including singular points.

Fix a rational chart \(G\theta\) for the twisted space and an inner
twisting \(D\) to \(L^*=G^*\rtimes\theta^*\) as in `InnerForm`.
A point of \(L^*(\bar F)\) is \(L\)-special if it occurs in a special
pair for \(D\) (Definition III.4.3). `StablyConjugateSpecial` compares
two such points by requiring equivalent special pairs over them.
The equivalence here is Definition III.3.5 on p. 502. In particular,
the discrepancy of the cochains after conjugation must lie in the
stable centralizer of the first point.

The first assertion says that two special pairs with the same
point are equivalent. This is why `HaveEquivalentSpecialPrenorms`
can test the prenorm condition and the stable relation on the two
points using separate existential choices of special pairs.

For every rational quasi-semisimple \(\delta=p\theta\), the theorem
asserts `SpecialPrenormConclusion` from `RegularPrenorm`. There is
a special prenorm \(\delta^*\) with quasi-split stable centralizer.
For every special pair realizing a prenorm, its stable centralizer
descends to \(F\), and the map given by the transporter makes
\(I_\delta\) an inner form of \(I_{\delta^*}\).

Finally, for any two rational quasi-semisimple elements \(\delta,\eta\)
the statement gives the equivalence

\[
  \delta\sim_{\mathrm{st}}\eta
  \quad\Longleftrightarrow\quad
  \text{there are stably conjugate special prenorms of }\delta
  \text{ and }\eta .
\]

The left side uses Definition III.1.1, p. 497. The right side uses the
relation on special points just described. The source derives existence
from III.3.4 and III.4.8, and the stable comparison from III.3.6. This
module states the result without assuming those propositions.
