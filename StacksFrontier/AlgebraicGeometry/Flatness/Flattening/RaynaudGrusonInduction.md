# The Raynaud–Gruson flattening induction from generic fibre freeness

Module `StacksFrontier.AlgebraicGeometry.Flatness.Flattening.RaynaudGrusonInduction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The proposition `FinitePresentationHasGenericFibreFreeBlowup` expresses the generic-fibre-free blowup input of Tag 0811 in the form used here. Given that input, `moduleFlatteningCentreBelow` establishes the existence of a flattening centre for all bounds on the dimensions of the fibre supports.

The proof is a strong induction on the bound. Off the support of the module no blowup is needed near a point. At a point of the support, elementary dévissage reduces the problem in étale neighbourhoods to a smooth affine chart with geometrically integral fibres whose relative dimension is below the bound. The lemma `hasFlatteningCentre_of_smoothChart` uses the generic-fibre-free blowup and the lower-dimensional flattening step, then combines the successive centres. The local centres are assembled into one on the base.

The theorem `hasFlatteningCentre_of_genericFibreFreeBlowup` applies the dimension induction to a quasi-compact source over a quasi-compact quasi-separated base, locally of finite presentation, with a finite-type quasi-coherent module that is finitely presented and flat over a quasi-compact protected open, and obtains a flattening centre avoiding that open. The generic-fibre-free blowup property is still an explicit hypothesis of the results of this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Flattening/RaynaudGrusonInduction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 4 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.FinitePresentationHasGenericFibreFlatteningBlowup`, `AlgebraicGeometry.finitePresentationHasGenericFibreFreeBlowup_of_genericFibreFlatteningBlowup`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
