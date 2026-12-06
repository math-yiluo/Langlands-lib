# Universe lifting preserves abelian sheafification

Module `StacksFrontier.CategoryTheory.Sites.UniverseLiftColimits`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For abelian presheaves on a site `(C, J)`, `isLocallyInjective_uliftFunctor` and `isLocallySurjective_uliftFunctor` show that lifting the universe of the values preserves the stated local properties. The lift does not change equalizer or image sieves, since sections and their lifts are canonically identified.

`preservesSheafification_uliftFunctor` deduces that the lift preserves sheafification equivalences if those are exactly the locally bijective maps in both coefficient universes. This statement concerns the inverted maps; the module docstring also announces that composing an abelian sheaf with the universe lift preserves colimits, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/UniverseLiftColimits.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 3 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Sheaves.UniverseLift.sheafCompose_uliftFunctor_preservesColimit`, `Stacks.Sheaves.UniverseLift.sheafCompose_uliftFunctor_preservesColimits`, `Stacks.Sheaves.UniverseLift.sheafifyCompose_uliftFunctor_preservesColimit`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
