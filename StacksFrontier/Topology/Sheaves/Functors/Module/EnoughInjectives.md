# Sheaves of modules on a ringed space have enough injectives

Module `StacksFrontier.Topology.Sheaves.Functors.Module.EnoughInjectives`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ringed space X whose space and structure sheaf lie in one universe u, the file registers two instances on the category of sheaves of modules over `structureSheafRing X`, the structure sheaf viewed as a sheaf of rings. `isGrothendieckAbelian_sheafOfModules` says that this category is Grothendieck abelian (Mathlib's `SheafOfModules.instIsGrothendieckAbelian`), and `enoughInjectives_sheafOfModules` deduces that it has enough injectives.

The instances are restated because instance search does not find Mathlib's through the passage from commutative rings to rings in `structureSheafRing`.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4½ Etat_0 6.2 | `enoughInjectives_sheafOfModules` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Functors/Module/EnoughInjectives.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
