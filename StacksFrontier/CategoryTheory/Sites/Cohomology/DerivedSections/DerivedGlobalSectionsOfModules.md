# Computing unbounded derived sections on K-injectives

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedSections.DerivedGlobalSectionsOfModules`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`moduleGlobalSections` takes a sheaf of modules on a ringed site to its abelian group of global sections. `homotopyModuleGlobalSections` applies it degreewise and takes the derived class, and `derivedModuleGlobalSections` is the total right derived functor with comparison `derivedModuleGlobalSectionsUnit`. `derivedSectionsOverObjectUnit` gives the corresponding comparison for sections over an object.

For a K-injective complex I, `globalSectionsKInjectiveIso` identifies the class of its complex of global sections `RingedSite.globalSectionsComplex X I` with RΓ(C, I), and `sectionsKInjectiveIso` does the same over a chosen object U. Both use invertibility of the corresponding derived comparison on K-injectives and the quotient comparison from complexes via homotopy to the derived category. The values are derived abelian groups.

The module docstring also lists, as main results, identifications of the degreewise images of a complex with these complexes of sections; they are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedSections/DerivedGlobalSectionsOfModules.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 7 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.ModuleSections.moduleGlobalSections_mapHomologicalComplex`, `Stacks.Cohomology.ModuleSections.sectionsOverObject_eq_toSheaf_comp_sheafSections`, `Stacks.Cohomology.ModuleSections.sectionsOverObject_mapHomologicalComplex`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
