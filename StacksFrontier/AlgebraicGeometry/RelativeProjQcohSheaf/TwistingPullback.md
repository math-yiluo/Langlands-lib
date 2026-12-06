# Multiplication and pullback on Laurent pieces

Module `StacksFrontier.AlgebraicGeometry.RelativeProjQcohSheaf.TwistingPullback`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an invertible module L on a scheme T, `laurentMul` gives the multiplication `L⊗ⁱ ⊗ L⊗ʲ → L⊗ⁱ⁺ʲ` on Laurent pieces by taking the forward map of the coherent multiplication isomorphism of Tag 01CU. For `g : T′ → T`, `laurentPullback` gives `g^*(L⊗ⁱ) → (g^*L)⊗ⁱ` on the pieces by taking the forward map of the integer tensor-power pullback comparison. Both definitions use integer degrees, including negative ones. The module docstring announces the pullback of the map ψ of a quadruple along a morphism of test schemes, its multiplicativity and its surjectivity in degree one, together with the multiplicativity of `laurentPullback`; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/TwistingPullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 2 are kept. The 13 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
