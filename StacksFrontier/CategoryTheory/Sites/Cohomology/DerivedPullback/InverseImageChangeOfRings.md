# Change of rings and short exact sequences with flat quotient

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedPullback.InverseImageChangeOfRings`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a map `α : O₁ ⟶ O₂` of commutative ring sheaves, `extendScalarsCompToSheafIso` compares extension of scalars on underlying abelian sheaves with tensoring by `O₂` regarded as an `O₁`-module (`restrictUnit`). `shortExact_map_extendScalars` carries a short exact sequence with flat third term to a short exact sequence by tensor exactness in this situation and reflection of exactness by the faithful forgetful functor.

In the auxiliary ringed-topos factorization, `shortExact_map_pullbackTopos_auxHomH` applies this to the change of structure ring on the same site. `InverseImagePreservesShortExact` records the separate requirement that the geometric half preserve short exact sequences when the underlying functor is a morphism of sites. `pullbackPreservesShortExact_of_auxHomG` assumes this requirement and preservation of flatness by the geometric half, then obtains preservation of short exact sequences with flat quotient for the original pullback. `pullbackPreservesShortExact_of_univ` takes the flatness-preservation input uniformly in the topoi. These are conditional reductions. The module docstring also announces a K-flatness consequence for pullbacks of complexes; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/InverseImageChangeOfRings.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 13 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Sheaves.InverseImageExactness.kFlat_pullbackComplex_of_univ`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
