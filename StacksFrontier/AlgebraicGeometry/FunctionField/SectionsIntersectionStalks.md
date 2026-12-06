# Recognizing regular sections in a function field

Module `StacksFrontier.AlgebraicGeometry.FunctionField.SectionsIntersectionStalks`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For integral X and a nonempty open V, `AlgebraicGeometry.exists_germToFunctionField_eq_of_forall_mem_range` shows that z ∈ K(X) is the generic germ of a regular section on V if z belongs to the image of 𝒪_{X,x} for every x ∈ V. Represent each stalk element by a section on a neighbourhood U_x of x and restrict the representative to U_x ∩ V. On overlaps the representatives have the same generic germ z, and injectivity of the generic germ for integral X gives compatibility. The sheaf condition glues them to the desired section. The equality of the image of Γ(X, V) with the intersection of the local rings, announced in the module docstring, is not in this file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 8.2.1 | `exists_germToFunctionField_eq_of_forall_mem_range` | partial |
| EGA | I 8.2.6 | `exists_germToFunctionField_eq_of_forall_mem_range` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FunctionField/SectionsIntersectionStalks.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.range_germToFunctionField_eq_iInter`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
