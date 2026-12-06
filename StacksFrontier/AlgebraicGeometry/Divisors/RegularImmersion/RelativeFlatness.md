# Images lie in the support of a defining quotient

Module `StacksFrontier.AlgebraicGeometry.Divisors.RegularImmersion.RelativeFlatness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any scheme morphism `i : Z → X` and point `z` of `Z`, `mem_idealQuotientSupport_definingIdealOfHom` places `i(z)` in the support of `𝒪_X` modulo the kernel ideal of `𝒪_X → i_*𝒪_Z`. The structure-sheaf map factors through that quotient. If the germ of the class of `1` were zero at `i(z)`, it would vanish on a neighbourhood. Its image upstairs would then have zero germ at `z`, contradicting that the stalk's unit is nonzero.

No immersion hypothesis is needed. The module docstring announces flatness of a morphism at the points of the image of a relative quasi-regular immersion (Tag 063T) and the ring-theoretic lemmas behind it; the file contains none of them.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/RegularImmersion/RelativeFlatness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 1 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
