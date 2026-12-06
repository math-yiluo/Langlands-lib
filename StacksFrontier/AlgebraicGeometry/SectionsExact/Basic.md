# Left exactness of sections

Module `StacksFrontier.AlgebraicGeometry.SectionsExact.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Evaluation at an object preserves finite limits in a functor category with finitely complete target (`Stacks.SectionsExact.preservesFiniteLimits_evaluation_obj`). Sections of sheaves on a site over an object do likewise (`preservesFiniteLimits_sheafSections_obj`), since the forgetful functor to presheaves preserves finite limits and evaluation computes them objectwise. For sheaves of modules over a sheaf of rings on a topological space the sections functor `secF R U` to abelian groups over an open U is therefore left exact (`preservesFiniteLimits_secF`): forgetting the module structure and then taking sections both preserve finite limits.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 II 4.1 | `preservesFiniteLimits_sheafSections_obj` | Clause 3 |
| SGA | 4½ Arcata 1.6.5 | `preservesFiniteLimits_secF` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionsExact/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
