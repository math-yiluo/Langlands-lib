# Transporting the first two arrows of a distinguished triangle

Module `StacksFrontier.CategoryTheory.Triangulated.DistinguishedOfIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a preadditive pretriangulated category with a zero object and additive integer shifts, `exists_distinguished_of_iso` takes composable `f : X ⟶ Y`, `g : Y ⟶ Z`, and isomorphisms `e₁`, `e₂`, `e₃` from the three objects to the vertices of a distinguished triangle `T`. Assuming the first two squares commute, it supplies `δ : Z ⟶ X⟦1⟧` so that `(f, g, δ)` is distinguished. The proof takes `δ = e₃.hom ≫ T.mor₃ ≫ e₁.inv⟦1⟧'` and transports distinguishedness along the resulting triangle isomorphism.

The module docstring also announces a transport of a distinguished triangle along an isomorphism of its second object alone; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Triangulated/DistinguishedOfIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `CategoryTheory.Pretriangulated.distTriang_of_iso_obj₂`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
