# The regular module in degree zero

Module `StacksFrontier.RingTheory.Dualizing.TrivialDualityKFlat`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file defines one object: `Stacks0BZE.unitObject R`, for a commutative ring `R : Type u`, the free module of rank one `ULift.{max v u} R` placed in degree zero of `D(ModuleCat.{max v u} R)`. It is the object at which derived coextension of scalars is evaluated to give `RHom_R(A, R)`.

The module docstring describes a comparison morphism for Stacks, Tag 0BZE on K-flat complexes and the reduction of that statement to its invertibility; none of that is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/TrivialDualityKFlat.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 42 declarations of the source file 1 are kept. The 41 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
