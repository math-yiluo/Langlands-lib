# Descending an affine basic-open cover to one stage

Module `StacksFrontier.AlgebraicGeometry.LimitApproxJoin.Shrink`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`SpecMap_preimage_iSup_basicOpen`: the inverse image of a union of basic opens D(a l) under Spec of a ring map φ is the union of the D(φ (a l)).

In the rest, c is a limit cone over a cofiltered diagram D of quasi-compact quasi-separated schemes with affine transitions, the index category lying in the scheme universe. `exists_stage_appTop_π_eq` lifts finitely many global sections g of the limit to one stage, through the filtered-colimit description of global sections.

Suppose now that the limit is quasi-affine and that the basic opens of g : Fin n → Γ(c.pt, ⊤) are affine and cover it. `exists_map_opensRange_toSpecΓ_eq_iSup_basicOpen` takes a quasi-affine stage i with lifts f of g and gives a transition j ⟶ i after which the image of `(D.obj j).toSpecΓ` is the union of the basic opens of the transported lifts. The two opens compared have the same inverse image in the spectrum of the sections of the limit, by the description of the image of a quasi-affine scheme over a covering family of affine basic opens, and this equality descends to a later stage of the diagram of spectra.

`exists_stage_affine_basicOpen_cover` chooses a quasi-affine stage and a stage carrying lifts, passes to a common stage and applies the previous result. It returns a stage j and lifts f of g whose basic opens are affine and cover `D.obj j`; affineness and covering are read back from the equality of opens.

The file cites Stacks Project Tags 07RN, 01Z0 (the sections of the limit as a colimit), 01Z4 (the descent of the equality of opens) and 01Z5 (the quasi-affine stage).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitApproxJoin/Shrink.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
