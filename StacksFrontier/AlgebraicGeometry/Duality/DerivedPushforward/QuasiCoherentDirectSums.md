# Degreewise comparison of triangles and coproducts

Module `StacksFrontier.AlgebraicGeometry.Duality.DerivedPushforward.QuasiCoherentDirectSums`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism between distinguished triangles in a derived category D(A), with any model `[HasDerivedCategory A]`, `isIso_homologyMap_hom₂_of_isIso_hom₃` transports an isomorphism on degree-q cohomology of the third terms to the middle terms, provided both first terms vanish in degrees q and q + 1. The dual-position result `isIso_homologyMap_hom₂_of_isIso_hom₁` uses vanishing of both third terms in degrees q − 1 and q. The proof identifies the two cohomology groups by the long exact sequences and uses the square's commutativity.

The lemmas `isIso_homologyMap_sigmaComparison_of_isIso_obj₃` and `isIso_homologyMap_sigmaComparison_of_isIso_obj₁` apply these tests to the coproduct comparisons of a triangulated functor Ψ from a pretriangulated category to a derived category, for a family of distinguished triangles. They assume the indicated coproducts exist; the triangles ∐ Ψ(T_k) and Ψ(∐ T_k) are then distinguished, and the vanishing is required on both of them. They transfer an isomorphism in one degree and do not state the derived pushforward coproduct theorem announced in the module docstring.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/DerivedPushforward/QuasiCoherentDirectSums.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 4 are kept. The 16 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
