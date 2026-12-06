# Pullback of K-flat complexes, from two stated hypotheses

Module `StacksFrontier.Topology.Sheaves.Cohomology.KFlat.PullbackOnRingedSpaces`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X → Y be a morphism of ringed spaces, with one universe u. The file proves that the degreewise pullback f^*K of a K-flat complex K of 𝒪_Y-modules is a K-flat complex of 𝒪_X-modules, granted two statements carried as hypotheses.

## The hypotheses

- `Stacks.SheafOfModules.KFlatPullback.StalkCriterion` (the stalk criterion, Tag 06YB) asks, for every ringed space Z and every complex M of 𝒪_Z-modules, that `Stacks.SheafOfModules.IsKFlat` hold if and only if M is `KFlatStalkwise`: at every point z the complex of stalks M_z is K-flat over 𝒪_{Z,z} (`CochainComplex.StacksKFlat`). The two implications are separate fields, `kFlat_of_kFlatStalkwise` and `kFlatStalkwise_of_kFlat`.
- `PullbackStalkComplexes` (Tag 0098 for complexes) asks, through its field `exists_extendStalk_iso`, that for every f, every point x and every complex M there exist some ring map φ : 𝒪_{Y,f(x)} → 𝒪_{X,x} with (f^*M)_x isomorphic to the extension of scalars of M_{f(x)} along φ. The ring map is not required to be the germ map of f.

## Main results

- `siteStalkRing R t` is the stalk at t of a sheaf of commutative rings R on a topological space; `extendStalk` is degreewise extension of scalars along a homomorphism of such stalk rings, and `kFlat_extendStalk` shows that it preserves K-flatness (Tag 06Y1). `kFlat_of_stalkIso` transports K-flatness along an isomorphism of complexes over a stalk ring.
- `kFlat_pullback hYB h98 f K hK`: from the two hypotheses and K-flatness of K, f^*K is K-flat. At a point x, the stalk criterion on Y makes K_{f(x)} K-flat, its extension of scalars is K-flat, the second hypothesis identifies it with (f^*K)_x, and the stalk criterion on X concludes.
- `kFlat_modulePullback` is the same statement with the pullback written as `StacksDraft.KFlat.modulePullback` and K-flatness as `AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat`, which agree with the first spellings by definition.

## Watch for

Both pullback theorems take the two hypotheses as arguments, so neither is Tag 06YC by itself, and no declaration here carries that tag. Statements about stalk rings are made over a sheaf of commutative rings on the opens of a topological space and applied to the structure sheaf of a ringed space.

The docstring cites Tags 0098, 06XZ, 06Y1, 06Y9, 06YB and 06YC.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/KFlat/PullbackOnRingedSpaces.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
