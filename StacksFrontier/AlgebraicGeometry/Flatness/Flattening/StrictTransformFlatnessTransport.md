# Transport of relative flatness for strict transforms

Module `StacksFrontier.AlgebraicGeometry.Flatness.Flattening.StrictTransformFlatnessTransport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

An already relatively flat quasi-coherent module has relatively flat strict transform under a blowup (`isFlatOver_strictTransformSheaf_of_isFlatOver`): the pullback is relatively flat and has no exceptional torsion to remove. Relative flatness is also invariant under compatible source and base isomorphisms with a matching module isomorphism (`isFlatOver_iff_of_schemeIsos`), and flatness of the strict transform depends on the module only up to isomorphism (`isFlatOver_strictTransformSheaf_of_iso`).

The theorem `isFlatOver_strictTransformSheaf_transport_comp` propagates flatness from the first blowup to a single blowup representing a successive blowup, given the matching centre support and an isomorphism over the base. The product-centre version `isFlatOver_strictTransformSheaf_mul` propagates it from I to I·J.

Given a flat comparison map between the base-changed schemes commuting with the two projections, `nonempty_pullback_strictTransformSheaf_iso_of_flat` identifies the pulled-back strict transform with the strict transform of the pulled-back module. When the base-change morphism is étale and the source comparison is flat, `exists_isFlatOverAt_strictTransformSheaf_iff_and_iso_of_etale` constructs such a map k, forming a cartesian square with the source comparison, and gives the isomorphism along with equivalence of relative flatness at y and at k(y); `exists_isFlatOverAt_strictTransformSheaf_iff_of_etale` keeps only the square and the equivalence. Specializing to an open of the base gives `isFlatOver_strictTransformSheaf_restrict`.

The statement that forming the strict transform commutes with restricting the base to an open, announced in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Flattening/StrictTransformFlatnessTransport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 12 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_isOpenImmersion_strictTransformSheaf_iso_restrict`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
