# Products of sections for projective charts

Module `StacksFrontier.AlgebraicGeometry.Constructions.MorphismToProjRatios`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any module sheaf L on a scheme and n ∈ ℕ, `secOf` sends a global section of `L^(⊗n)` to its corresponding morphism from the tensor unit. `secOf` is inverse to `Stacks.SectionProduct.globalSection` (`globalSection_secOf`, `secOf_globalSection`). Multiplication `mulSections` is induced by multiplying in those tensor powers and agrees with the product of the section ring (`mulSections_globalSection`); `resTop_mulSections` says that its restriction to an open is multiplication by the first factor applied to the restriction of the second. A scalar factor in the second restricted section can be extracted by linearity (`resTop_mulSections_smul_right`).

For L invertible, `nonvanishingOpen_mulSections` identifies the nonvanishing open of a product with the intersection of the nonvanishing opens of its factors. Also `mulSections_comm` exchanges the factors after transporting along `n + m = m + n`, using the trivial self-braiding of an invertible module. For invertible L, `resTop_mulSections_smul_left` follows from commutativity and the right rule. These statements concern section multiplication, not a new construction of a morphism to Proj: the datum `ψ`, the ratios `ψ(a)/ψ(f)ⁿ` and the chart morphism that the module docstring describes are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/MorphismToProjRatios.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 38 declarations of the source file 12 are kept. The 26 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 3 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
