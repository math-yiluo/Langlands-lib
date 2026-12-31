# Weyl comparison for admissible triples

`AdmissibleTriple.weylComparison` proves the two implications in
[`WeylComparisonStatement`](AdmissibleTripleInputs.md). It applies
[`weylComparison_of_central`](TripleWeylReduction.md) to
[`centralWeylCriterion`](CentralWeylCriterionProof.md). This criterion relates
membership in the stable centralizer to membership of the induced torus
action in the centralizer Weyl group at the mark.

Suppose \(x^{-1}\) induces the given torus map \(w\). When \(x\) carries the
admissible pairs, the alignment gives a map of tori matching the endoscopic roots
by comparison of the geometric characters. The alignment can change the
representative by an element of the target stable centralizer. The criterion
places the resulting change of torus map in the centralizer Weyl group.
It therefore preserves the target root pairs, so \(w\) also matches the roots.

Pair transport entails that \(x\) twisted-conjugates the special points.
In the converse this is a hypothesis alongside the endoscopic equivalence of \(w\).
For each Galois element \(\sigma\), let \(a,b\) be the toral factors of the two
special cochains at \(\sigma\). The [cochain calculation](TripleDiscrepancy.md)
shows that \(x^{-1}a\,\sigma(x)b^{-1}\) stabilizes the target point and acts
on the target torus by the discrepancy of \(w\). The criterion thus identifies
the special cochain condition with membership of every discrepancy in the
target centralizer Weyl group. This gives the discrepancy assertion for pair
transport and recovers `D.Identifies` in the converse.
