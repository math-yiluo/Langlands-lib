# Fraction representatives in prime residue fields

Module `StacksFrontier.RingTheory.UniversalHomeomorphism.Examples.BaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Ideal.exists_div_algebraMap_residueField_eq`: for a prime `q` of a commutative ring `S`, every element of the residue field `κ(q)` is a quotient `y∕z` of the images of elements `y, z ∈ S` with `z ∉ q`. The element is lifted to the localization `S_q` through the residue map, the lift is written as a fraction with denominator outside `q`, and the equality follows after multiplying by the image of the denominator, which is nonzero.

Three private lemmas show that surjectivity of the map of spectra is stable under base change along a pushout square (the second half of Stacks Tag 00FI): a nonzero fibre ring `K ⊗_R S` over a residue field stays nonzero after extending `K`, and its base change along the pushout is again nonzero.

The module docstring also announces base-change results for surjective ring maps, for the power condition on residue fields and for closed-embedding and homeomorphism criteria on spectra; those results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/UniversalHomeomorphism/Examples/BaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 4 are kept. The 20 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 4 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
