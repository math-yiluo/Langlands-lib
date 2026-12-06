# Types of algebraic structure

Module `StacksFrontier.Topology.Sheaves.AlgebraicStructure.Defs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file bundles a category of algebraic structures with a forgetful functor to sets and its defining categorical properties.

`AlgebraicStructureType` consists of a category C and a functor F : C ⥤ Type v that is faithful and reflects isomorphisms. C has small limits and filtered colimits (`HasLimits`, `HasFilteredColimits`), and F preserves both. These properties are instance fields, declared as instances after the structure, so they are found by instance synthesis for any `AlgebraicStructureType`.

This is the library's bundle for Tag 007M. The objects of C lie in universe u, its morphisms in v, and F takes values in `Type v`, so that the existence and preservation conditions are indexed by diagrams of the same size. The module docstring also mentions a lemma recovering the four properties from the bundle, which the file does not contain.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [007M](https://stacks.math.columbia.edu/tag/007M) | `AlgebraicStructureType` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/AlgebraicStructure/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 12 are kept. The 1 left out are not needed by the results for which the extract is made: `algebraicStructureType_properties`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
