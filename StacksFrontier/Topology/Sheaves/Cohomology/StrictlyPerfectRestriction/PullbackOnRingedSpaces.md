# Pullback of strictly perfect complexes along a morphism of ringed spaces

Module `StacksFrontier.Topology.Sheaves.Cohomology.StrictlyPerfectRestriction.PullbackOnRingedSpaces`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X → Y be a morphism of ringed spaces, with the spaces, rings and sections in one universe, and let f^* be the pullback of sheaves of modules, `RingedSpaceModuleAdjunction.modulePullback f`.

- `mapFiniteFreeIso`: an additive functor F from 𝒪_Y-modules to 𝒪_X-modules with F(𝒪_Y) ≅ 𝒪_X satisfies F(𝒪_Y^{⊕n}) ≅ 𝒪_X^{⊕n}. Additivity is an explicit argument, not an instance.
- `modulePullbackStructureModuleIso`: f^*𝒪_Y ≅ 𝒪_X, from Mathlib's `SheafOfModules.pullbackObjUnitToUnit`.
- `modulePullbackFiniteFreeIso`: f^*(𝒪_Y^{⊕n}) ≅ 𝒪_X^{⊕n}.
- `isDirectSummandOfFiniteFree_modulePullback`: f^* carries a direct summand of a finite free 𝒪_Y-module to a direct summand of a finite free 𝒪_X-module, since a functor carries a retract to a retract.
- `isStrictlyPerfect_modulePullback` (Tag 09U6): applying f^* termwise to a strictly perfect complex of 𝒪_Y-modules gives a strictly perfect complex of 𝒪_X-modules. Strictly perfect means here: finitely many nonzero terms, each a direct summand of a finite free module (Tag 08C4). The pullback has no new nonzero terms because f^* sends zero objects to zero objects.

The finite free module 𝒪^{⊕n} is a biproduct of n copies of the structure sheaf, so the isomorphism for it comes from f^* preserving finite biproducts, f^* being a left adjoint.

The comparison map f^*𝒪_Y → 𝒪_X is invertible because taking inverse images of opens along a continuous map is a final functor (the imported instance `Stacks.Cohomology.StrictlyPerfectPullback.opensMap_final`). The implementation notes also speak of an older universe-0 statement of the same lemma in another file; that file does not contain it.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09U6](https://stacks.math.columbia.edu/tag/09U6) | `isStrictlyPerfect_modulePullback` | for every morphism of ringed spaces f : X ⟶ Y (rings and sections in one universe), the termwise pullback f^* of a strictly perfect complex of O_Y-modules is strictly perfect |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/StrictlyPerfectRestriction/PullbackOnRingedSpaces.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
