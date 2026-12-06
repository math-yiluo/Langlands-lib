# Divided power rings

Module `StacksFrontier.RingTheory.DividedPowers.Ring.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`DividedPowerRing` bundles a type `carrier` with a commutative ring structure `commRing` (an instance), an ideal `ideal` and divided powers `dividedPowers : DividedPowers ideal` on it; `DividedPowerRing.of` is its constructor, and a divided power ring coerces to its carrier type. Morphisms of divided power rings in the sense of Tag 07GU are Mathlib's `DividedPowers.DPMorphism`; the file defines no category structure.

The module docstring also announces the category of divided power rings, its forgetful functor, the existence of small limits and a corepresentability criterion; the file does not contain these.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07GU](https://stacks.math.columbia.edu/tag/07GU) | `DividedPowerRing` | divided power rings |
| [07GU](https://stacks.math.columbia.edu/tag/07GU) | `DividedPowers.DPMorphism` | homomorphisms of divided power rings |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/DividedPowers/Ring/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 38 declarations of the source file 8 are kept. The 30 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
