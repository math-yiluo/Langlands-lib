# K-flat complexes as a resolving class for derived pullback

Module `StacksFrontier.Topology.Sheaves.Cohomology.KFlatAndDerivedPullback.ResolvingDatum`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file defines one structure, `AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.PullbackKFlatInput`, a proposition about all morphisms of ringed spaces f : X → Y (one universe u). Its two fields are:

- `kFlat_pullback` (Tag 06YC): the degreewise pullback f^*K of a K-flat complex K of 𝒪_Y-modules is a K-flat complex of 𝒪_X-modules;
- `quasiIso_pullback`: degreewise pullback carries a quasi-isomorphism between K-flat complexes to a quasi-isomorphism, the claim made inside the proof of Tag 06YJ.

Together with the existence of K-flat resolutions (Tag 06YS), these make the K-flat complexes a class on which degreewise pullback can be derived (Tag 079W). Both fields are quantified over every morphism of ringed spaces, not over one f. K-flatness is `KFlat` on `Modules Y`, and pullback is written `StacksDraft.KFlat.modulePullback`.

The file proves nothing about the structure; `pullbackKFlatInput` in `ResolvingDatumUnconditional` proves it. The docstring also cites Tag 06YB, from which the source deduces both fields.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/KFlatAndDerivedPullback/ResolvingDatum.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
