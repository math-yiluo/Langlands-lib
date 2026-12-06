# Common opens from a compatible function-field isomorphism

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.CommonOpen`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let two integral schemes be locally of finite type over a base and have generic points mapping to the same base point. An isomorphism of their generic residue fields that respects the base residue-field maps gives birationality over the base (`AlgebraicGeometry.birationalOver_of_residueFieldIso`). At a generic point the local ring is the residue field; the resulting compatible local-ring isomorphism spreads to a birational partial map defined on a dense open. The birationality criterion then yields nonempty open subschemes isomorphic over the base (`AlgebraicGeometry.exists_nonempty_open_iso_of_residueFieldIso`). No global isomorphism is asserted. The module docstring announces the full equivalence of the three conditions of Tag 0552; the file proves only the implications from the residue-field isomorphism.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 6.5.5 | `birationalOver_of_genericStalkIso` | (ii) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/CommonOpen.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 9 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.birationalOver_tfae_of_isIntegral`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
