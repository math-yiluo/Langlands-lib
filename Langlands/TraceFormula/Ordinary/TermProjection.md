# Central projection of individual trace terms

For a term \(T\), a set of classes \(s\), a test \(f\) and a central subgroup
\(Z\) with subgroup \(\Gamma\), `TraceTerm.projected` is the integral
\[
  \int_{\Gamma\backslash Z}
     \operatorname{tr}_T(s,\mu,f_z)\,\zeta(z)\,d\nu(z),
  \qquad f_z(x)=f(zx).
\]
Here \(z\) is the chosen representative of each coset. The trace is taken on
the selected isotypic subspace before multiplying by the weight of the term.

Assume the translate estimates for a finite family, a continuous character
trivial on \(\Gamma\), trivial action of \(\Gamma\) in every term, and a
right invariant probability measure on the quotient. Under the topological
and measure hypotheses of `TraceFamily.projected_expansion`,
`TraceFamily.term_projection` proves integrability for **each** term and gives
its sum over all classes in \(s\) with central character \(\zeta\). The
summand is the term's multiplicity trace times the character evaluated on
\(f\). A class can occur here even if the weighted coefficient of the family
vanishes.

The proof applies `TraceFamily.projected_expansion` and
`TraceFamily.projected_expansion_all` from `ProjectedTrace` to a family with
one term of weight one. The estimates and triviality on \(\Gamma\) restrict
to this family. The resulting separate integrability justifies moving the
finite sum outside the integral in `TraceFamily.projected_eq_sum`.
