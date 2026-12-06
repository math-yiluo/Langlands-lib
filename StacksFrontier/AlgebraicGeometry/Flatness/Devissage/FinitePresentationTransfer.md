# Finite presentation of the finite map in an elementary dévissage

Module `StacksFrontier.AlgebraicGeometry.Flatness.Devissage.FinitePresentationTransfer`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If f is locally of finite presentation and D is an elementary dévissage of a module over f, `finitePresentation_π` shows that its finite map π from the supporting closed subscheme to the smooth scheme is of finite presentation. The composite from the closed subscheme to the original base is locally of finite presentation via the closed immersion, the étale source neighbourhood and f. Cancellation of the locally finite-type maps from the base neighbourhood to the original base and from the smooth target to the base neighbourhood gives local finite presentation of the finite map. Finiteness supplies quasi-compactness and quasi-separatedness. This is the finite-presentation assertion for π in Tag 057T.

The equivalences between finite presentation of F, G and π_* G, near the distinguished points and on stalks, that the module docstring announces are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [057T](https://stacks.math.columbia.edu/tag/057T) | `finitePresentation_π` | finite presentation of π |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Devissage/FinitePresentationTransfer.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 1 are kept. The 16 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
