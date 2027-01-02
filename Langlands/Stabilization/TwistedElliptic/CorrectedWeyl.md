# The centralizer Weyl criterion at a rational lift

`CorrectedWeylStatement` concerns a rational lift `v` for a twisted inner
form and an adelic character over a number field. Suppose `x` fixes the
translated point under twisted conjugation and carries the ambient torus of
`v` to itself with conorm action `w`. Then `x` belongs to the stable
centralizer of the translated point if and only if `w` belongs to the
endoscopic centralizer Weyl group at the marked conorm `v.a.c`.

This is the rational-lift analogue of
`AdmissibleTriple.CentralWeylCriterionStatement` in `EndoscopicIndexReduction`.
The restriction to the character of the original rational resolution is
part of `Corrected.Lift`. The translated pair need not be special. The
criterion connects Weyl discrepancies of linked conorms with the stable
centralizer condition in equivalence of pairs, as needed for the uniqueness
clause of `Corrected.Indexing`.
