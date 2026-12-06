# Quasi-separatedness over a locally Noetherian base

Module `StacksFrontier.AlgebraicGeometry.Morphisms.FiniteType.LocallyNoetherian`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If `f : X ⟶ S` is locally of finite type and `S` is locally Noetherian, the instance `quasiSeparated_of_locallyOfFiniteType` gives quasi-separatedness of `f`. The source is locally Noetherian by local finite type, and the quasi-separatedness result for morphisms from such a scheme applies. No quasi-compactness assumption is needed.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01T7](https://stacks.math.columbia.edu/tag/01T7) | `quasiSeparated_of_locallyOfFiniteType` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/FiniteType/LocallyNoetherian.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
