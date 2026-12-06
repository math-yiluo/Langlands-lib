# Stalk of a pulled-back module

Module `StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.PullbackStalk`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of schemes f : X ⟶ Y, an 𝒪_Y-module G and x ∈ X, `pullbackStalkEquiv` gives an 𝒪_{X,x}-linear equivalence (f^* G)_x ≃ 𝒪_{X,x} ⊗_{𝒪_{Y,f(x)}} G_{f(x)}. The scalar extension uses the stalk map of f. The equivalence is chosen, by `Exists.choose`, from the corresponding existence theorem for morphisms of ringed spaces, so nothing is recorded about its values. It requires neither flatness of f nor quasi-coherence of G. The description of the equivalence on germs and the consequences for associated points that the module docstring announces are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/AssociatedPoints/PullbackStalk.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 1 are kept. The 17 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
