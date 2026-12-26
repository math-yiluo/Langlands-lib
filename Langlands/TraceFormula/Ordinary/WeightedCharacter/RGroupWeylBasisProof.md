# Transferring the basis to the splitting cover

The theorem `RGroup.weylBasis` proves `RGroup.WeylBasisStatement`. It
combines two results: `RGroup.quotient` (module `RGroupQuotientProof`,
proving `RGroup.QuotientStatement`) and `RGroup.cover` (module
`RGroupCoverProof`, proving `RGroup.CoverStatement`).

## Section, span and independence

`RGroup.quotient`, applied to the normed carrier of \(b\), provides a
normalized section of \(W\to\mathcal R\). For each such section \(t\),
it shows that the operators \(A(r)=U(t(r))\) span the same space as all
the \(U(w)\). It also gives a multiplier \(\eta\) for \(A\) whose values
have modulus one. The family \(A\) is indexed by the finite group
\(\mathcal R\). By the dimension bound, \(|\mathcal R|\) is at most the
dimension of the span of its range. The criterion
`linearIndependent_iff_card_le_finrank_span` then gives linear
independence of the \(A(r)\).

## The lift to the cover

Apply `RGroup.cover` to \(\mathcal R\) and \(\eta\). This gives the
existence of a finite splitting cover. For a given finite splitting cover
\(p:E\to\mathcal R\) with splitting function \(\xi\), the
projective-to-linear correspondence sends the projective action \(A\) to
a representation \(R\) with \(R(e)=\xi(e)^{-1}A(p(e))\). The conditions of
`SmoothBasis` for \(\ker p\) and \(\chi=\xi|_{\ker p}\) are checked as
follows.

- Centrality of \(\ker p\) is part of the splitting cover.
- For \(z\in\ker p\), normalization of the section gives
  \(A(p(z))=U(t(1))=U(1)=1\), so \(R(z)=\chi(z)^{-1}\cdot 1\).
- The norm assertion of `RGroup.cover` shows that \(\xi\) has modulus one
  because \(\eta\) does. Thus each \(R(e)\) preserves the norm of the
  carrier, and hence the positive form, by
  `LinearMap.norm_map_iff_inner_map_map`.
- Each \(R(e)\) commutes with \(\rho\), because \(U(t(p(e)))\) does and
  \(\rho(g)\) is linear.
- Spanning (the private lemma `span_lift`): by surjectivity of \(p\),
  each \(r\) is \(p(e)\) for some \(e\), and then \(A(r)=\xi(e)R(e)\) is a
  multiple of \(R(e)\). Hence the span of the \(A(r)\), which
  contains every \(G\)-endomorphism of \(V\) by hypothesis, lies in the
  span of the \(R(e)\).
- Independence (the private lemma `independent_lift`): for
  \(e\notin\ker p\), the operator \(R(e)\) is a multiple of \(A(p(e))\)
  with \(p(e)\neq 1\). By linear independence, \(A(1)=1\) lies outside
  the span of the \(A(r)\) with \(r\neq 1\), so it lies outside the span
  of the \(R(e)\) with \(e\notin\ker p\).
