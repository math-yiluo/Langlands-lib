# Exactness of the geometric inverse-image functor

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedPullback.InverseImageExactness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ringed-topos site morphism whose underlying functor is a morphism of sites, `toposHom` forms the corresponding morphism on sheaves of sets. `ringCompare` identifies the inverse-image ring transported through that morphism with the ring of the auxiliary factorization. The proof compares both ring inverse images as adjoints and checks that the structure maps agree.

`directImageModulesIso` and `pushforwardIso` compare the module direct images after transport across the ring isomorphisms. Uniqueness of left adjoints gives `pullbackIsoInverseImageModules`, identifying geometric pullback with inverse image of modules followed by change along a ring isomorphism. Since inverse image and this equivalence preserve finite limits, `preservesFiniteLimits_pullbackTopos_auxHomG` does as well; the left adjoint preserves finite colimits. `inverseImagePreservesShortExact` therefore gives exactness of that geometric half.

`pullbackPreservesShortExact` applies the auxiliary factorization to the original pullback for a short exact sequence with flat third term. It assumes that pullback preserves flatness along every morphism of ringed topoi (`PullbackPreservesIsFlatUniv`). The module docstring also announces a K-flatness assertion for pullbacks of complexes; it is not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 IV 13.7 | `preservesFiniteLimits_pullbackTopos_auxHomG` | special case |
| SGA | 4 IV 13.7 | `inverseImagePreservesShortExact` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/InverseImageExactness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 29 declarations of the source file 28 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Sheaves.InverseImageExactness.kFlat_pullbackComplex`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
