# The free presheaf of modules on a representable is flat

Module `StacksFrontier.Algebra.Category.ModuleCat.Presheaf.FlatFreeYoneda`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `O` be a presheaf of commutative rings on a category `C`. `Stacks.PresheafOfModules.FlatFreeYoneda.isFlat_freeObj` proves that the free presheaf of `O`-modules on a presheaf of types `F` is flat. At each object its sections are a free module on the value of `F`, so the result follows from the criterion for flatness of module presheaves by objectwise flatness. The modules and the types generating them use the ring universe.

`Stacks.PresheafOfModules.FlatFreeYoneda.isFlat_freeYoneda` specializes to `F = Hom_C(-,U)`, with the ring universe equal to the morphism universe of `C`. Here flatness is the library's `AlgebraicGeometry.SheafOfModules.PresheafOfModules.IsFlat`: exactness of tensoring with the presheaf. The file proves flatness of the free presheaf; it does not construct an extension by zero of sheaves. The module docstring also lists invariance of flatness under isomorphism; it is not in this file.

References: Stacks Project, Tags 03EV and 03ES.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Presheaf/FlatFreeYoneda.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.PresheafOfModules.FlatFreeYoneda.isFlat_of_iso`, `Stacks.PresheafOfModules.FlatFreeYoneda.isFlat_of_iso_freeYoneda`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
