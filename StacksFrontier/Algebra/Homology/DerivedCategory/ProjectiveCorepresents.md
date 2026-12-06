# Projective objects corepresent cohomology

Module `StacksFrontier.Algebra.Homology.DerivedCategory.ProjectiveCorepresents`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let C be an abelian category with a derived category, P an object of C and Y an object of D(C). The additive map `homologyFromSingle` sends f : P[q] ⟶ Y, where P[q] is P concentrated in degree q, to P ≅ H^q(P[q]) ⟶ H^q(Y), the cohomology of f in degree q; it is natural in Y (`homologyFromSingle_comp`). By `bijective_homologyFromSingle_of_isGE` it is bijective when `Y.IsGE q`, with no hypothesis on P.

When P is projective the map is bijective for every Y in the unbounded derived category (`bijective_homologyFromSingle_of_projective`), so P[q] corepresents H^q on all of D(C). The proof uses the truncation triangle τ<q Y ⟶ Y ⟶ τ≥q Y. By `from_singleFunctor_obj_eq_zero_of_isLE_of_projective`, every map from P[q] to an object concentrated in degrees ≤ n with n < q vanishes; this applies to τ<q Y and to its shift, so composing with Y ⟶ τ≥q Y is bijective on maps out of P[q], and H^q of that map is an isomorphism.

When C is R-linear for a ring R, the cohomology functors of D(C) are R-linear (`homologyFunctor_linear`), the map is R-linear (`homologyFromSingleLinearMap`), and for P projective it is a linear equivalence natural in Y (`homologyFromSingleLinearEquiv`). The module docstring also lists a separate additive equivalence; the file has only the R-linear one.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/ProjectiveCorepresents.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 13 are kept. The 3 left out are not needed by the results for which the extract is made: `DerivedCategory.homologyFromSingleAddEquiv`, `DerivedCategory.homologyFromSingleAddEquiv_apply`, `DerivedCategory.homologyFromSingleAddEquiv_comp`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
