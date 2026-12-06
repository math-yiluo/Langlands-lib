# Multiplication of an invertible sheaf with its inverse power

Module `StacksFrontier.AlgebraicGeometry.PicardBaseChange.InversePairing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an invertible sheaf `L` on a ringed site with the stated weak sheafification and local bijectivity hypotheses, `tensorPowerMulIsoNegOne` constructs the isomorphism from `L^{⊗ 1} ⊗ L^{⊗ -1}` to the unit `𝒪`. The construction interchanges the factors, identifies the first power with `L`, applies the successor isomorphism at exponent `-1`, and reindexes `L^{⊗ (-1 + 1)}` as `L^{⊗ 0}`. It does not require multiplication isomorphisms with coherence for all integer exponents.

`sectionMulNegOne` pairs sections over an object of the site by applying this isomorphism to the image of their pure tensor under sheafification. On a scheme, `globalSectionsMulNegOne` gives the specialization to global sections, taking values in the ring of global functions.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 5.4.4 | `tensorPowerMulIsoNegOne` | opposite-power case (1, -1) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PicardBaseChange/InversePairing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
