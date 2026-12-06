# The connecting map for an admissible short exact sequence

Module `StacksFrontier.Algebra.DifferentialGraded.Module.ConnectingHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an admissible short exact sequence K → L → M of right DG A-modules with maps f and g, let s : M → L and π : L → K be graded maps with gs = 1, πf = 1 and ker π = im s. `IsAdmissibleShortExact.decomposition` gives fπ + sg = 1. The map `DifferentialGradedModule.connectingHom` is δ = π d_L s : M → K[1]. The Leibniz term through s vanishes under π, and d_L² = 0 with the decomposition gives δ d_M = −d_K δ, accounting for the sign of the shifted differential.

For another compatible splitting, put h = π(s′ − s). The new connecting map minus the first is d_K h − h d_M. `connectingHom_homotopic` reads h as a degree −1 map into K[1]; `toHomotopyCategory_map_connectingHom_eq` gives equality in the homotopy category.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09JU](https://stacks.math.columbia.edu/tag/09JU) | `connectingHom` | clause (i): δ = π ∘ d_L ∘ s is a morphism M ⟶ K[1] of differential graded A-modules |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4½ Etat_0 1.2.4 | `toHomotopyCategory_map_connectingHom_eq` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/ConnectingHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
