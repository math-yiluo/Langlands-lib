# Unbounded derived sections on an open

Module `StacksFrontier.AlgebraicGeometry.DerivedPushforward`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme X and open U, `homotopySectionsOn` applies sections to integer cochain complexes and then localizes the target at quasi-isomorphisms. K-injective resolutions give the existence of the right derived functor. `derivedSectionsOn` is the resulting functor from D(𝒪ₓ) to D(Γ(U,𝒪ₓ)), with no boundedness hypothesis. The same file names `derivedPushforwardUnit`, the canonical comparison exhibiting `Stacks.Duality.derivedPushforward f` as the unbounded right derived direct image. The derived categories are the locally small models. No composition theorem is asserted here: the Leray comparison RΓ(f⁻¹V, -) ⟶ RΓ(V, -) ∘ Rf_* and the criteria for its invertibility, which the module docstring describes, are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/DerivedPushforward.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 4 are kept. The 16 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
