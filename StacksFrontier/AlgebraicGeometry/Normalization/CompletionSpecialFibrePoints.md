# Special-fibre points under completion

Module `StacksFrontier.AlgebraicGeometry.Normalization.CompletionSpecialFibrePoints`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R → S` be flat and induce an isomorphism `R/I ≅ S/IS` for an ideal `I ⊆ R`. `tensorProduct_includeLeft_bijective_of_isNilpotent_ideal_map` says that `B → B ⊗[R] S` is bijective for every `R`-algebra `B` in which `IB` is nilpotent, by the base-change criterion for `I`-power torsion. Taking `B` to be the residue field of a prime containing `I` gives `isIso_fiber_of_flat_quotient_iso`; the fibre of `Spec S ⟶ Spec R` over that prime is then the spectrum of its residue field. `isIso_fiberToSpecResidueField_of_isPullback_adicCompletion` gives the analogous statement for a projection after completion of a Noetherian local base, at points over the special fibre, using flatness and the unchanged quotient by the maximal ideal.

For a flat `p : Y ⟶ X` and a closed point `y`, if the fibres over all specializations of `p(y)` are the corresponding residue-field spectra, `isClosed_singleton_and_comap_vanishingIdeal` gives that `p(y)` is closed, its preimage is `{y}`, and the vanishing ideal sheaf of `p(y)` pulls back to that of `y`. Flatness lifts generalizations from points of those fibres, proving closedness downstairs from closedness upstairs. For the ideal identity the closed point's pullback is the reduced singleton fibre, so its defining ideal is the vanishing ideal of that singleton.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Normalization/CompletionSpecialFibrePoints.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
