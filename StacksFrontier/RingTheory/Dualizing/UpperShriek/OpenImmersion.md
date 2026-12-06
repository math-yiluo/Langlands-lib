# Adjunction and derived equivalence helpers

Module `StacksFrontier.RingTheory.Dualizing.UpperShriek.OpenImmersion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file holds two private declarations.

- `Dualizing.adjunctionOfModel`: for a ring map `f : R →+* S`, a functor `F : D(R) ⥤ D(S)` that is a total left derived functor of extension of scalars, with the natural transformation `alpha` and the universal property `hF` given as arguments, is left adjoint to derived restriction of scalars along `f`.
- `Dualizing.mapDerivedCategory_isEquivalence`: an equivalence `e : C ≌ D` of abelian categories with additive functor induces an equivalence of derived categories. The induced equivalence of cochain complexes reflects and preserves quasi-isomorphisms, so it is a localized equivalence and descends to the derived categories.

The module docstring announces the case of Stacks 0C0H for a bijective ring map; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/UpperShriek/OpenImmersion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `Dualizing.upperShriekFunctor_iso_derivedExtensionScalars_of_bijective`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
