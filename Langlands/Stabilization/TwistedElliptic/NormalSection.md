# Translating continuous sections modulo the marked torus

Let $j$ denote the full marking, $S$ the image of the marked torus and $n_w$ the chosen lifts `normalLift`. For a function $u$ from the Weil group to the full dual torus, `SectionOver u` consists of continuous homomorphisms $c$ into the ambient matrix group satisfying
\[
 c(w)(j(u(w))n_w)^{-1}\in S.
\]
`NormalSection` is the case $u=1$. The datum's own splitting supplies one if its dual group equals $S$. More generally, `normalSectionOfAction` uses a continuous homomorphism lifting into the extension and inducing the required action on the full marking. The ratio lemma of `MarkedWeil` puts the discrepancy in $S$ under `AmbientMarking`.

## Translation and its inverse

Under `AmbientMarking`, the discrepancy from $n_w$ of any such $c$ lies in the full marking by compatibility with the norm. The full dual torus is commutative, so $c(w)$ acts on it by the Galois action of $n_w$. For a continuous crossed homomorphism $a$ into that torus, `SectionOver.shift` therefore gives a continuous homomorphism $w\mapsto j(a(w))c(w)$. Suppose $a(w)u(w)$ and $v(w)$ restrict to the same point on the image torus. Their ratio is a pullback along the norm by `restrict_eq_iff`, so the matrix of the ratio belongs to $S$. The matrix $j(a(w))$ centralizes $S$. Multiplying the old discrepancy by this marked ratio gives precisely the discrepancy for $v$.

For a `WeilLift` of the given cocycle and any `FullLift` $M$, the restrictions of $a(w)$ and $M.u(w)$ agree. `sectionEquiv` applies the shift from $1$ to $M.u$ and uses the pointwise inverse crossed homomorphism for the reverse direction. The two compositions cancel on each matrix. This defines an equivalence with sections **modulo the marked torus**. `sectionOfNormal` uses inclusion into the translated neutral centralizer to get a `TranslationSection`. When this centralizer equals $S$, `translationSection_iff_normal` gives both directions for existence.

This is a matrix calculation extending `ToralSection` in the comparison of the marked data of Labesse (2004), IV.3, pp. 517–518, with the lifting constructions of Kottwitz–Shelstad (1999), §§7.1–7.2. It leaves existence of the starting section and the crossed lift as hypotheses of the equivalence.
