# Concatenating Koszul-regular sequences

Module `StacksFrontier.RingTheory.Koszul.Concatenation.KoszulRegularAppend`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If `f` is Koszul-regular and the image of `g` in the quotient by `(f)` is Koszul-regular, then `Koszul.koszul_regular_append` proves that their concatenation is Koszul-regular. The Koszul complex of the concatenation is the total complex of the tensor bicomplex of the two sequences. The augmentation for the first sequence is a quasi-isomorphism onto the quotient and stays one after tensoring with the free terms of the second Koszul complex, and a comparison of total homology for bounded bicomplexes (proved here by reversing gradings to use a cochain version, Tag 0133) reduces positive homology to the Koszul complex of the image of the second sequence.

The module docstring also lists the converse (Tag 068M), the quasi-regular concatenation (Tag 0667) and the independence of generators (Tag 066A); none of them is proved in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0669](https://stacks.math.columbia.edu/tag/0669) | `koszul_regular_append` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Koszul/Concatenation/KoszulRegularAppend.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
