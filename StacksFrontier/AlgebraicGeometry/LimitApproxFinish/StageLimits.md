# Recognizing inverse limits from affine spectra and two opens

Module `StacksFrontier.AlgebraicGeometry.LimitApproxFinish.StageLimits`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isLimitSpecMapCone` says that the spectrum turns a colimiting cocone of commutative rings into a limiting cone of schemes, since Spec is a right adjoint; the index lies in the universe of the rings and need not be filtered.

`isLimitOfCompatibleOpensPair` takes a cone c over a cofiltered diagram of schemes and two families of opens V₁, V₂ of the stages, compatible by inverse image, which the legs pull back to opens U₁, U₂ of the vertex, and which cover one stage. If the restricted cones over V₁, over V₂ and over their intersection are limiting, so is c. The proof indexes V₁, V₂ and V₁ ⊓ V₂ by the three-element type `CompatibleOpensPairIndex`, through `CompatibleOpensPair.family` and `CompatibleOpensPair.vertexFamily`, checks that this family is closed under intersection, and applies the imported criterion `isLimitOfCompatibleOpensCover` for intersection-closed covers. `CompatibleOpensPair.preimage_inf_compatible` and `CompatibleOpensPair.preimage_inf_eq_of_preimage_eq` give the compatibility of the intersection. Here the index universes are free.

`Scheme.quasiCompact_terminal_from_gluePair` shows that the gluing of two quasi-compact schemes along open immersions from a common scheme is quasi-compact over the terminal scheme.

The file cites Stacks Project Tags 07RN and 01YT; it does not prove Tag 07RN.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitApproxFinish/StageLimits.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
