# Comparison of two Tor amplitude predicates

Module `StacksFrontier.Homology.TorAmplitude.ProjectiveResolutionModel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring `R` and a bounded-above, termwise flat, K-flat cochain complex `P`, `hasTorAmplitude_iff_hasTorAmplitude0DJF` equates Tor amplitude `[a, b]` for `Q(P)` (Tag 0652) with the test on `P` using chosen projective resolutions of modules (Tag 0DJF). The first test uses a supplied derived tensor bifunctor with certified left derived comparisons against modules in degree zero. Modules lie in the universe of `R`, and the derived category is its standard model.

The derived test reduces to the cohomology of the termwise tensor `P ⊗_R M` by boundedness and flatness. K-flatness of `P` makes the augmentation from the resolution of `M` a quasi-isomorphism after tensoring with `P`, so the resolution test yields the same cohomology groups. `tensorSwapIso`, built from the braiding, exchanges the two factors of a tensor product of complexes, `K ⊗ L ≅ L ⊗ K`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/TorAmplitude/ProjectiveResolutionModel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
