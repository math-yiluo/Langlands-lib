# Sections of pullbacks on affine opens

Module `StacksFrontier.AlgebraicGeometry.PullbackSections.Affine`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of schemes f : Y ⟶ X and a quasi-coherent module F on X, sections of the pullback over an affine open V can be computed by extending scalars from a compatible affine open U of X.

## Section maps and comparison isomorphisms

- `AlgebraicGeometry.Scheme.Modules.stacksPullbackSection` takes a section of any module over U to a section of its pullback over V ⊆ f⁻¹(U). It applies the adjunction unit over U and restricts to V. The companion lemmas give naturality in the module, compatibility with composition and equality of scheme morphisms, and agreement with restriction along open immersions.
- `AlgebraicGeometry.quasicoherentPullbackSectionsIso` takes a ring map R → S and a quasi-coherent module G on Spec R. It identifies extension of scalars of its global sections to S with the global sections of the pullback to Spec S. The theorem `quasicoherentPullbackSectionsIso_hom_one_tmul` identifies the image of 1 ⊗ a with the adjunction unit on a.
- `AlgebraicGeometry.affinePullbackSectionsBaseChangeIso` assumes U and V are affine, V ⊆ f⁻¹(U), and F is quasi-coherent. It identifies Γ(Y, V) ⊗ Γ(F, U), tensored over Γ(X, U) via `f.appLE`, with Γ(f*F, V).
- `affinePullbackSectionsBaseChangeIso_one_tmul` sends 1 ⊗ a to the pullback section on V.
- `AlgebraicGeometry.Scheme.Modules.sectionsLinearMap` makes the map of a morphism of modules on sections over an open a linear map over the ring of functions on that open.

The affine proof identifies a quasi-coherent module with the sheaf associated to its global sections and uses `pullbackTildeIso`. For the two-open comparison, pullback composition and open-immersion restriction transport this construction along the two affine charts.

The module docstring also announces naturality of the base-change comparison in the module, which is not in the file.

References are Stacks Project Tag 01I9 and Tag 01BG.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PullbackSections/Affine.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 32 declarations of the source file 29 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.affinePullbackSectionsBaseChangeIso_natural`, `AlgebraicGeometry.affinePullbackSectionsBaseChangeIso_tmul`, `AlgebraicGeometry.extendScalars_hom_tmul`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.Scheme.Modules.pullbackSection` is `AlgebraicGeometry.Scheme.Modules.stacksPullbackSection` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
