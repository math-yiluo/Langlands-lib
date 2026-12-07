# Finite tensor expansions of local Weil-restricted tests

Let \(L/K\) be a finite extension of number fields, let \(n\) be the matrix rank, and let \(s\) be a finite set of finite places of \(K\). For \(p\) a finite place of \(K\), `finiteTensorGLCoordinates` identifies \(\mathrm{GL}_n(K_p\otimes_K L)\) with the product of \(\mathrm{GL}_n(L_q)\) over \(q\mid p\). `finiteWeilProductTest` is the pullback of a product of Schwartz–Bruhat functions through this identification.

`WeilFiniteTensorExpansionStatement` has two clauses.

- Every Schwartz–Bruhat function on \(\mathrm{GL}_n(K_p\otimes_K L)\) is a finite linear combination of `finiteWeilProductTest` functions.
- Suppose that at each \(p\in s\) the terms of a finite combination have indices \(j\in I_p\), coefficients \(c_{p,j}\), and upper factors \(g_{p,j,q}\) for \(q\mid p\). The product of these combinations is a sum of level tensors indexed by \((j_p)_{p\in s}\), with coefficients \(\prod_{p\in s} c_{p,j_p}\). The factor at \(q\mid p\) in the corresponding level tensor is \(g_{p,j_p,q}\), as given by `upperFiniteTestFamily`. In particular, when \(I_p\) has one element, the factors over \(p\) are the same in every level tensor.

## Proof

`weilFiniteTensorExpansion` proves both clauses. Pull the test function back through the inverse coordinate homeomorphism. The external products span the Schwartz–Bruhat space on the resulting finite product by `SchwartzBruhat.span_piTensor`. Index the support of a finitely supported linear combination by `Fin d` and evaluate the expansion in the original coordinates.

For the second clause, `upperFiniteTestFamily` assigns the factor at \(q\) using the place under \(q\). The equality `upperFiniteTestFamily_apply` recovers the \(q\)-factor of the original family over \(p\). This identifies each `finiteWeilLocalTensorTest` with `finiteWeilProductTest`. The remaining equality is `Fintype.prod_sum`.

The expansion is internal to the Library. It combines the spanning theorem for Schwartz–Bruhat functions on a finite product with the completion coordinates and level tensors in `BaseChangeLocalTensorTest`.
