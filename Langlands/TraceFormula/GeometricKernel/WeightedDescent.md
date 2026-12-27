# Descending a weighted orbital summand

Let \(L\) be a discrete subgroup of a closed subgroup \(C\) of \(G\),
and let \(D\) denote \(L\) viewed inside \(C\). Suppose \(u(cx)=\chi(c)u(x)\)
and \(wu\) is left \(L\)-invariant. The function `fiberWeight` integrates
\(\chi(c)w(cx)\) over \(D\backslash C\) using quotient representatives.
`weightedDescent` multiplies this value by \(u(x)\) at a representative of
\(C\backslash G\).

`weightedDescent_mk` shows that the product is independent of the outer
representative. Bring \(u(x)\) inside the fiber integral and use its
transformation rule. The integrand is then \((wu)(cx)\). Its invariance
under \(D\) and right invariance of the fiber measure give the result.
The separate weight may depend on representatives under these general
hypotheses.

For compatible quotient measures using counting measure on the discrete
subgroups, `integral_weightedDescent` assumes measurability of \(wu\)
and integrability on \(L\backslash G\). It proves integrability of the
product on \(C\backslash G\) and equality of the two integrals. The proof
identifies counting measures under the subgroup equivalence and applies
`quotientInStagesKernel` to the descended product. At each outer coset
the kernel is the pushforward of the fiber measure. Integration against
the composed kernel gives both the outer integrability and the equality.
No finite covolume is required. This generalization of character descent
does not assert pointwise convergence of the separate weight.
