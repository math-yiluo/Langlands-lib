# Objectwise collapse for a composite of right derived functors

Module `StacksFrontier.AlgebraicGeometry.AffineMorphismCohomology.Collapse`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `G : C ⥤ D` and `T : D ⥤ E` be additive and left exact between abelian categories. Assume enough injectives in `C` and `D`, derived categories for `D` and `E`, and that `G` sends injectives to objects right acyclic for `T`. For an object `A` whose positive right derived functors of `G` vanish, `objIso` identifies `Rⁿ(T ∘ G)(A)` with `RⁿT(G(A))` for every natural degree `n`.

## The resolution comparison

Apply `G` to an injective resolution `I` of `A` and compare with an injective resolution `J` of `G(A)`. If the comparison commutes with the augmentations in degree zero, `quasiIso_comparison` shows it is a quasi-isomorphism: the augmentation of `G(I)` is a quasi-isomorphism by `G`-acyclicity of `A`, and the augmentation of `J` is one by definition. Since the source of both augmentations is concentrated in degree zero, the condition in that degree suffices.

The terms of `G(I)` are `T`-acyclic by hypothesis, and the terms of `J` are injective, hence also `T`-acyclic. Applying `T` therefore induces an isomorphism on homology by `isIso_homologyMap_map`. For the chosen resolutions, `canonicalDesc` constructs the augmentation-preserving comparison; `objIso` inserts its homology isomorphism between the two computations by injective resolutions. The result here is objectwise. The module docstring also announces independence of the choices, the degree-zero compatibility, naturality and a natural isomorphism; none of these is in the file, whose sections for them are empty.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineMorphismCohomology/Collapse.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 9 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.AcyclicCollapse.natIso`, `Stacks.AcyclicCollapse.natIso_hom_app`, `Stacks.AcyclicCollapse.objIso_hom_chosen`, `Stacks.AcyclicCollapse.objIso_hom_eq`, `Stacks.AcyclicCollapse.objIso_hom_naturality`, `Stacks.AcyclicCollapse.rightDerived_map_comp_comparison`, `Stacks.AcyclicCollapse.toRightDerivedZero_comp_objIso_hom`.
- 6 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
