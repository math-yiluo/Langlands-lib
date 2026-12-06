# The homotopy category of right DG modules

Module `StacksFrontier.Algebra.DifferentialGraded.Module.HomotopyCategory`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a DG algebra A over a commutative ring, `DifferentialGradedModule.homotopyRel` identifies homotopic morphisms of right DG A-modules. The zero, negative and sum of degree −1 homotopies give `Homotopy.refl`, `Homotopy.symm` and `Homotopy.trans`; pre- and postcomposition preserve the relation. Thus `homotopyRelCongruence` makes it a congruence, and `HomotopyCategory` is the category quotient. `toHomotopyCategory` sends a map to its class, without changing the underlying objects. Since the relation is already a congruence, two maps have the same class exactly when they are homotopic, not merely when they agree on cohomology.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09JQ](https://stacks.math.columbia.edu/tag/09JQ) | `HomotopyCategory` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/HomotopyCategory.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
