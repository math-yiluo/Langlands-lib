# Independence of the choice of generators

Module `StacksFrontier.RingTheory.Koszul.Concatenation.GeneratorIndependence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Koszul.regularity_of_generators_of_eq_span_range` shows that quasi-regularity, H₁-regularity, and Koszul regularity transfer from one generating sequence of an ideal to another of the same length. The three transfers are separate implications.

For quasi-regularity the degreewise canonical maps have equal ranges, and finiteness upgrades a surjective endomorphism of the source degree to an injection. For Koszul homology a change-of-generators matrix and its adjugate induce maps between the two Koszul complexes; quasi-regularity of g, which follows from its H₁-regularity, makes the determinant invertible modulo the ideal, and the ideal kills positive Koszul homology, so vanishing passes from g to f.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [066A](https://stacks.math.columbia.edu/tag/066A) | `regularity_of_generators_of_eq_span_range` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Koszul/Concatenation/GeneratorIndependence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
