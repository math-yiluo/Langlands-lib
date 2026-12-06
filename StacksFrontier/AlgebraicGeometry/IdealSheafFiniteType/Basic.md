# Approximation of closed subschemes by finite-presentation ones

Module `StacksFrontier.AlgebraicGeometry.IdealSheafFiniteType.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a quasi-compact quasi-separated scheme Y, `isSupOfFinitePresentation_of_qcqs` proves that a quasi-coherent sheaf of ideals K : `Y.IdealSheafData` is the supremum of the sheaves of ideals contained in K that cut out closed subschemes of finite presentation over Y. For a closed immersion f : X ⟶ Y, `isLimit_finitePresentationCone_of_qcqs` applies this to the kernel of f and constructs the limit structure exhibiting X as the inverse limit in `Over Y` of the finite-presentation closed subschemes of Y containing it. The containment reverses on passing from ideals to closed subschemes.

`exists_fg_le_map_eq` and `exists_fg_le_forall_map_eq` shrink an ideal to a finitely generated subideal with the same images under a finite family of ring maps, provided those images are finitely generated: each generator of an image lies in the span of finitely many images of ideal elements. `fg_ideal_of_fg_basicOpen` and `fg_ideal_of_fg_cover` test finite generation of a sheaf of ideals on a basic-open cover of an affine open, via localization, and hence on any family of affine opens covering Y. In the sheaf construction, `exists_le_fg_at_chart` keeps the sheaf of ideals unchanged on a given finite family of affine charts where it is already finitely generated, while making it finitely generated and retaining specified sections on a further affine chart V; the new sheaf is the intersection with the pushforward along the inclusion of V of the ideal cut out by a finitely generated ideal of Γ(Y, V), whose value over V is computed by `ideal_map_ofIdealTop_ι`. Quasi-separatedness supplies the finite basic-open covers of intersections used in this step (`exists_finset_basicOpen_cover_inter`); comparison of the ideals on the old charts uses the sectionwise kernel test `mem_ker_ideal_of_forall_restrict`, which only asks for a cover of the preimage. Induction on a finite affine cover (`exists_le_fg_of_list`) gives a subideal finitely generated on every affine open and containing each prescribed section, which yields the supremum.

The locally Noetherian case that the module docstring describes is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09ZP](https://stacks.math.columbia.edu/tag/09ZP) | `isLimit_finitePresentationCone_of_qcqs` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/IdealSheafFiniteType/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 14 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.finitePresentation_subschemeι_of_isLocallyNoetherian`, `AlgebraicGeometry.isLimit_finitePresentationCone_of_isLocallyNoetherian`, `AlgebraicGeometry.isSupOfFinitePresentation_of_isLocallyNoetherian`, `Stacks.IdealSheafFiniteType.fg_ideal_of_isLocallyNoetherian`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 4 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
