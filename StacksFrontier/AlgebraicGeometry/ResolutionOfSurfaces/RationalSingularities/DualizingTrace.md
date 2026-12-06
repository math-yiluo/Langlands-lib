# The base-ring action on global sections

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.DualizingTrace`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a rational singularity situation `S` with modification `f : X ⟶ Spec A`, `structureRingHom` is the ring map `A ⟶ Γ(X, 𝒪_X)`, the inverse of the isomorphism `Γ(Spec A, 𝒪) ≅ A` followed by `f` on global sections. For an `𝒪_X`-module `F`, `globalSectionsModule` is `Γ(X, F)` with its scalars restricted along that map, an `A`-module. The file holds only these two definitions: its module docstring announces the trace map `H⁰(X, ω_X) ⟶ ω_A` of Tag 0BBU and results on it that are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/DualizingTrace.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 2 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
