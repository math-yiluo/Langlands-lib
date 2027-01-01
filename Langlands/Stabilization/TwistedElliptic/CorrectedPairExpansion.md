# The full elliptic trace with a rational complement

`CorrectedPairExpansionStatement` is a proposed correction of Labesse (2004), Theorem V.3.2, p. 527. The all-pair identity `PairExpansionStatement` fails in universe zero by `not_pairExpansionStatement`. Here a special endpoint need only exist on the portion evaluated by pairs. The indexing uses the ordinary parameter of Mœglin–Waldspurger (2016), vol. 2, VII.1.1–2, pp. 749–756.

## Formula

Use the number-field chart with quasi-semisimple origin and `SplitRegular`, and a character trivial on rational points. The assertion includes existence of a frame, both families of normalized measures, and rational, stable and pair representative systems $\Gamma,S,P$. For **any** such choices let $\chi$ be the ordinary label on the rational elliptic points and $\ell$ the special label on the underlying points of the pairs. Select any set $C$ of labels of elliptic special models. For each test function the proposed equality is

$$T_e(f,\omega)=\tau(L)\left(
  \sum_{B\in P,\ \ell(B)\in C}\frac{O_{q_B}^{\kappa_B}(f^0)}{\widetilde\iota_{G^*}(q_B,\kappa_B)}
  +\sum_{p\in S,\ \chi(p)\notin C}\frac{1}{\widetilde\iota_G(p)}
      \sum_{[\kappa]=\omega} O_p^\kappa(f^0)\right).$$

Here $f^0$ is the average with `M.dz`, the first summand uses `AdmissiblePair.term`, and the second uses `M.characterBlock N` of V.2.1, pp. 524–525. The common factor is $\tau(L)=J(L)\tau(G)/d(L)$ with $\tau(G)$ given by `M.ambientTau` and $d(L)$ by `N.index`. The assertion requires summability of the full rational and pair families and specifies each of the two displayed outer sums by `HasSum`. For $U=C$ and $U=C^c$ respectively, its value must be

$$\sum_{q\in\Gamma,\ \chi(q)\in U}
\frac{1}{\tau(G)/d(L)}\frac{\tau(I_q)}{\iota_G(q)}\,O_q^\omega(f^0),$$

using exactly the terms of `EllipticMeasures.term` from V.1.2. This keeps the rational centralizers and orbital measures, including those at singular points, until their contributions have been compared.

## Choices of the selection

For `MW.specialLabels` all admissible pairs in $P$ occur. When every rational elliptic point has a special prenorm equipped with an elliptic model, the complementary series is empty for this choice. For `MW.tripleLabels`, a label is selected precisely when it is realized by at least one admissible triple. The full fibre is used even when several triples give the label. The second sum then retains also the special labels for which there is no such triple. Neither case imposes vanishing of any omitted contribution.
