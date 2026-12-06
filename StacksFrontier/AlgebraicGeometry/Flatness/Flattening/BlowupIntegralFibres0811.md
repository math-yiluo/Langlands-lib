# Flattening on a surjective open after a blowup

Module `StacksFrontier.AlgebraicGeometry.Flatness.Flattening.BlowupIntegralFibres0811`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let S be quasi-compact and quasi-separated, U ⊂ S quasi-compact open, and f : X → S affine, flat, and finitely presented with geometrically integral fibres. Suppose F is a quasi-coherent finite-type module, finitely presented on f⁻¹(U), and flat over S at the generic points of the fibres over U. `AlgebraicGeometry.exists_isAdmissibleBlowup_opens_finitelyLocallyFree_surjective` produces a finitely presented centre disjoint from U, a U-admissible blowup S′, and an open V ⊂ X ×_S S′ surjecting onto S′ on which the strict transform of F is finite locally free. A uniform rank on V is not asserted.

`AlgebraicGeometry.exists_freeAtPointOfRank_of_isFlatOverAt_over_open` (for f of finite presentation with geometrically integral fibres, F finitely presented on f⁻¹(U), and x a generic point of its fibre over a point of U at which F is flat over S) makes F free of some finite rank near x, by Tag 080Q applied to the base change of f over U; the flatness of the fibre stalk that this tag needs is automatic, since the local ring of the fibre at x is its function field. The rank strata are open on U, so quasi-compactness leaves finitely many ranks. The rank decomposition reduces to constant rank and the affine basic-open case.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0811](https://stacks.math.columbia.edu/tag/0811) | `exists_isAdmissibleBlowup_opens_finitelyLocallyFree_surjective` | the full statement under hypotheses (1)-(4) of the source: a U-admissible blowup and an open of the base change on which the strict transform is finitely locally free and which surjects onto the blowup |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Flattening/BlowupIntegralFibres0811.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
