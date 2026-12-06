# The normal closure in a tower of fields

Module `StacksCore.FieldTheory.Normal.Closure`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For compatible towers of fields `K → N → L` and `M → N → L`, `normalClosure' K M N L` regards the relative normal closure `normalClosure K N L` as an intermediate field of `L/M`. It contains the image of `M` because the image of the given `K`-algebra map `N → L` lies in the normal closure and `M → L` factors through that map. The global instance `normalClosure.algebraOfTower` gives the corresponding `M`-algebra structure.

The file adds the `mk_iff` attribute to Mathlib's `IsNormalClosure`, which generates `isNormalClosure_iff`, unfolding the predicate into its defining conditions.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BMG](https://stacks.math.columbia.edu/tag/0BMG) | `normalClosure.algebraOfTower` | 2, containment |
| [09DT](https://stacks.math.columbia.edu/tag/09DT) | `IntermediateField.normalClosure` | the relative normal closure |
| [0BMG](https://stacks.math.columbia.edu/tag/0BMG) | `IntermediateField.normalClosure` | relative normal closure (covers 1 and 2) |
| [09DT](https://stacks.math.columbia.edu/tag/09DT) | `normalClosure.normal` | normal |
| [09DT](https://stacks.math.columbia.edu/tag/09DT) | `normalClosure.is_finiteDimensional` | finite dimensional |
| [09DT](https://stacks.math.columbia.edu/tag/09DT) | `IsNormalClosure.equiv` | unique |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksCore/FieldTheory/Normal/Closure.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 3 are kept. The 17 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
