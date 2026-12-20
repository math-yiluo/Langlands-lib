# The twisted standard index and dual cone

In `Langlands.TraceFormula.TwistedParabolic`, let $\Delta$ be the simple relative roots for the maximal split torus $i$ and generic cocharacter $\nu$. Given a permutation $\sigma$ of $\Delta$, `Orbit σ` is the quotient by integral powers, and `Index σ` is its power set. `roots σ I` pulls $I$ back to an ordinary subset $J$ of the character lattice. In the twisted application $\sigma$ is the permutation induced by the rational base point stabilizing the minimal pair. The definitions work for any permutation. In particular, they do not require finite order on the split centre.

The `indices hG hi σ` enumeration uses finiteness of the relative roots. In `Relative σ I`, real functions on the complementary orbits, `finrank_relative` computes the dimension `exponent σ I` by the dimension formula for a finite product. The sign is $(-1)^{\texttt{exponent}\ \sigma\ I}$. For the whole group there are no coordinates and `strict` is one. At a wall any zero coordinate excludes the point.

Write $\varpi_a$ for `ArthurRelative.weight` at the full simple system, dual to the simple coroots and zero on the common root kernel. The $O$ coordinate of `project` is
$$
 |O|^{-1}\sum_{a\in O}\varpi_a(H),\qquad O\notin I.
$$
These are the restricted weight coordinates of the projection. Indeed the weights outside $J$ kill the coroot span of $J$ and are permuted by a based action. Averaging the coordinates projects onto the fixed vectors. An alternative dual basis for the **averaged** projected coroots in Müller–Wakatsuki consists of orbit sums, larger by the positive factors $|O|$. The strict tests are identical. The identification of the coordinate space with the fixed part of the relative space for a group automorphism is separate from the dimension calculation here.

`projectedHeight` applies this map to $H_0(\xi x)-p$ on the full adelic group. `cutoff` is the integer indicator of strict positivity of every coordinate. They use a chosen representative of `ParabolicRationalCosets` for the standard subgroup $P_J$. The height uses the minimal Iwasawa compact, rational character restriction and adelic norms of `ArthurTruncation.height`. Representative independence is stated in `CutoffStatement`.

## Sources

* Labesse–Waldspurger, `labesse-waldspurger-2012-friday-morning-seminar`, `1204.2888.tex` SHA-256 `05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`, ch. 2, lines 4495–4576 (orbit bases and `bijpartor`), 4690–4698 and 5180–5183 (cones), ch. 3, lines 5622–5665 and 6701–6710 (heights and rational classes), lines 9516–9519 (geometric diagonal). The erratum at lines 17403–17404 sets the upper group to the full twisted group in the translation formula on printed p. 150. The direct cone test uses that full upper group and needs no translation identity.
* Müller–Wakatsuki, `muller-wakatsuki-2607-18870-v3`, PDF SHA-256 `4394d09801144080ef2b3fd373731d6f7728082672b7713cbd7a8b56ed317f6a`, §2 pp. 3–5 and §12 p. 17. In their rational component setting take only $P\supseteq P_0$. Their auxiliary unitary character is trivial in §12. The index and cutoff involve no auxiliary character or convergence claim.
