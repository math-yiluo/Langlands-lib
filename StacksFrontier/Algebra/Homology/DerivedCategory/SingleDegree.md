# Objects with cohomology in a single degree

Module `StacksFrontier.Algebra.Homology.DerivedCategory.SingleDegree`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an abelian category C with a chosen derived category, `nonempty_iso_singleFunctor_homologyFunctor` identifies an object X in both D≤ⁿ and D≥ⁿ with its degree-n cohomology placed in degree n, up to isomorphism. `nonempty_iso_singleFunctor_homologyFunctor_of_isZero` obtains the same conclusion from vanishing in all other degrees. The proof first represents X by a stalk, then evaluates its cohomology in degree n. The statement is existence of an isomorphism.

`liftingHomologyFunctor` records cohomology as a lift through cochain localization. For an additive exact functor between abelian categories, `mapHomologicalComplexHomologyFunctorIso` gives a natural cohomology comparison on complexes by exactness on each short complex; `stacksMapDerivedCategoryHomologyFunctorIso` descends it to derived categories. The module docstring also lists, as a main result, that an exact functor preserves the vanishing of Hʲ on the derived category; that statement is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/SingleDegree.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 5 are kept. The 1 left out are not needed by the results for which the extract is made: `CategoryTheory.Functor.isZero_homologyFunctor_mapDerivedCategory_obj`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `CategoryTheory.Functor.mapDerivedCategoryHomologyFunctorIso` is `CategoryTheory.Functor.stacksMapDerivedCategoryHomologyFunctorIso` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
