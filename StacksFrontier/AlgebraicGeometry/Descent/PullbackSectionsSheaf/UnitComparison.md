# The structure sheaf and the pullback adjunction

Module `StacksFrontier.AlgebraicGeometry.Descent.PullbackSectionsSheaf.UnitComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`AlgebraicGeometry.Scheme.unitModule` is the structure sheaf as an object of `X.Modules`, with an instance saying it is quasi-coherent. For `f : X ⟶ Y`, `Scheme.Modules.unitToPushforwardUnit` is the canonical morphism `𝒪_Y ⟶ f_* 𝒪_X`. `Scheme.Modules.unitToPushforwardUnit_comp` shows these morphisms are compatible with composition, through the comparison of `(f ≫ g)_*` with `g_* f_*`; it holds sectionwise by definition.

`Scheme.Modules.stacksPullbackUnitIso` is an isomorphism `f^* 𝒪_Y ≅ 𝒪_X`: Mathlib's comparison map, invertible because the functor on opens induced by `f` is final. `Scheme.Modules.pullbackUnitIso_homEquiv` identifies its adjoint transpose under the pullback–pushforward adjunction with `unitToPushforwardUnit f`.

The module docstring also announces the identification of global sections with morphisms from the structure sheaf and compatibilities of the pullback isomorphism with composition; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Descent/PullbackSectionsSheaf/UnitComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 6 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.Scheme.Modules.pullbackUnitIso` is `AlgebraicGeometry.Scheme.Modules.stacksPullbackUnitIso` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
