# Compact containment modulo the Levi

`Langlands.TraceFormula.Local.EquisingularSupportStatement` is a geometric
lemma for the equisingular case in Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue* I, II.1.2, pp. 185–186. It concerns the
test function in the integral and its variation under central translation.

Let \(F\) be a nonarchimedean local field of characteristic zero. Use
the parabolic data in `ParabolicHeights`, with Levi inclusion \(i\)
and twisted chart \(j\) from the base parabolic. Suppose the full
twisted centralizer of \(j(p)\) has a smooth affine model whose neutral
component factors through the Levi. No semisimplicity of \(p\) is assumed.

* Given a compact set \(S\subset G(F)\), there is a compact set
  \(K\subset G(F)\) such that, for all \(y\) sufficiently near \(p\)
  in \(M(F)\),
  \[
    x^{-1}j(y)\theta(x)\in S \quad\Longrightarrow\quad x\in i(M(F))K.
  \]
  The neighborhood and \(K\) may depend on \(S\). The same \(K\)
  works for the entire neighborhood.
* Given a locally constant compactly supported test function \(f\) on
  \(G(F)\), every sufficiently small \(z\) near \(1\) in the center of
  \(M(F)\) satisfies, simultaneously for all \(x\in G(F)\),
  \[
    f(x^{-1}j(zp)\theta(x))=f(x^{-1}j(p)\theta(x)).
  \]

## Origin of the two assertions

The formulation is internal. To see the reason for the uniformity in
the first assertion, write \(x=i(m)uk\) in Iwasawa coordinates. Compact
support bounds the conjugated Levi coordinate and the twisted commutator
of \(u\), by the closed embedding in `ParabolicChart.product`. At the
equisingular point the twisted adjoint action has no fixed vectors on
the Lie algebra of the radical. Thus the linear part of the commutator
is invertible. Its determinant is invariant under twisted Levi conjugacy
and remains away from zero nearby. The triangular law in
`LeviCoordinates.ExpCoordinates` allows inversion by successive corrections
along the radical filtration.

For the second assertion, apply the first to the support of \(f\).
For \(x=i(m)g\) the multiplier of the original orbit point is
\(g^{-1}i(z)g\) by centrality. On compact sets of \(g\) this multiplier
is uniformly close to \(1\) as \(z\) tends to \(1\). A sufficiently small
left translation fixes \(f\) everywhere. The statement concerns the
orbital tests before integration and imposes no condition on a character
or on measures.
