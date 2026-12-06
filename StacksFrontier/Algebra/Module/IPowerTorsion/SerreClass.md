# Power-torsion modules form a Serre class

Module `StacksFrontier.Algebra.Module.IPowerTorsion.SerreClass`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finitely generated ideal I of a commutative ring R, `isSerreClass_isIPowerTorsion` states that the modules in which each element is annihilated by some positive power of I form a Serre class. The zero module has this property. For submodules the claim follows by injectivity and for quotients by lifting an element across a surjection. Closure under extensions uses the exact-sequence theorem for I-power torsion with I finitely generated. The exponent may depend on the element.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A6K](https://stacks.math.columbia.edu/tag/0A6K) | `isSerreClass_isIPowerTorsion` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Module/IPowerTorsion/SerreClass.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
