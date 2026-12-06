# Quasi-coherent modules form a Grothendieck abelian category

Module `StacksFrontier.AlgebraicGeometry.QuasiCoherent.Coherator.Grothendieck`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any scheme `X`, `quasicoherent_hasSeparator` gives a separator of the category `QCoh(𝒪_X)` of quasi-coherent modules. By `Stacks.AlgebraicGeometry.Coherator.exists_isCardinalGenerated_mem` every local section of a quasi-coherent module lies in the image of a quasi-coherent `cardinalBound X`-generated module mapping to it, so these modules form a separating family; it is essentially small (Tag 077M), and the coproduct of a small set of representatives is a separator. `quasicoherentModules_isGrothendieckAbelian` (an instance, the second assertion of Tag 077P) combines this with `quasicoherentModules_isGrothendieckAbelian_of_hasSeparator`, which supplies the other axioms. No hypothesis on `X` is needed, and the colimit assertion of Tag 077N is not used.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [077P](https://stacks.math.columbia.edu/tag/077P) | `quasicoherentModules_isGrothendieckAbelian` | grothendieck_qcoh |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QuasiCoherent/Coherator/Grothendieck.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
