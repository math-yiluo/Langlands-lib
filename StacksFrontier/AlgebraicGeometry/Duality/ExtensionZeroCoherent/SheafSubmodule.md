# Inverse images and induced maps of module subsheaves

Module `StacksFrontier.AlgebraicGeometry.Duality.ExtensionZeroCoherent.SheafSubmodule`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism `f : M ⟶ N` of module sheaves on a scheme and a subsheaf `Q ⊆ N`, `AlgebraicGeometry.sheafSubmoduleComap` forms the inverse image sectionwise. Naturality makes it stable under restriction, and sheaf locality of membership in `Q` makes it a subsheaf. If `P ⊆ M` lies in that inverse image, `AlgebraicGeometry.sheafSubmoduleMap` is the induced map from `P` to `Q`; `AlgebraicGeometry.sheafSubmoduleMap_comp_ι` says it is compatible with `f` and the inclusions, and `AlgebraicGeometry.cancel_sheafSubmodule_ι` says that a map into a subsheaf is determined by its composite with the inclusion.

The criterion `AlgebraicGeometry.sheafSubmodule_eq_top_of_affine` says that a subsheaf containing all sections over each affine open is the whole sheaf. The affine opens form a basis and the criterion for belonging to the subsheaf is local. The lemmas `AlgebraicGeometry.sheafTop_toSubmodule` and `AlgebraicGeometry.sheafTop_obj` describe the sections of the top subsheaf, and the isomorphism `AlgebraicGeometry.sheafTopIso` identifies the top subsheaf with the ambient sheaf via the inclusion.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 0 2.11 | `sheafSubmoduleComap` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/ExtensionZeroCoherent/SheafSubmodule.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 8 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.sheafSubmoduleMap_zero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
