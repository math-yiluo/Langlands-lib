# Pullback of quasi-isomorphisms between K-flat complexes

Module `StacksFrontier.Topology.Sheaves.Cohomology.KFlatAndDerivedPullback.ResolvingDatumUnconditional`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X → Y be a morphism of ringed spaces, with one universe.

`AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.quasiIso_modulePullback_of_kFlat`: if s : K → L is a quasi-isomorphism between K-flat complexes of 𝒪_Y-modules, its degreewise pullback f^*s is a quasi-isomorphism. The mapping cone of s is K-flat (`kFlat_mappingCone`) and acyclic, its pullback is acyclic by `acyclic_pullback_of_kFlat_of_acyclic`, and the pullback of the cone is the cone of f^*s.

`pullbackKFlatInput` proves the structure `PullbackKFlatInput` of `ResolvingDatum` with no hypotheses: its first field is `kFlat_modulePullback_unconditional` (Tag 06YC), its second the theorem above. The docstring also cites Tags 06YJ and 079W.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/KFlatAndDerivedPullback/ResolvingDatumUnconditional.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
