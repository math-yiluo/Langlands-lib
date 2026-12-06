# Acyclic complexes compute affine derived direct image

Module `StacksFrontier.AlgebraicGeometry.QuasiCoherent.Coherator.AffinePushforwardLeray`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of ringed spaces, the file supplies bounded-below right-derived direct image and records that injective modules are acyclic for direct image and that modules embed in acyclic ones. `isIso_derivedPushforwardUnit_app_of_plus_of_rightAcyclic` proves that a bounded-below complex with acyclic terms computes even the unbounded derived direct image. For an affine morphism of schemes, quasi-coherent modules are acyclic for direct image by the affine higher-image vanishing theorem.

`isIso_derivedPushforwardUnit_app_of_isAffineHom` removes the bounded-below condition for a complex whose terms are all quasi-coherent. In any fixed cohomological degree, stupid truncation below a sufficiently low degree leaves the ordinary pushforward cohomology unchanged and also leaves the derived pushforward cohomology unchanged, using the affine upper bound. The bounded-below comparison applies to the truncated complex and gives the result degree by degree. This is the affine case of Tag 0G9N; the broader quasi-compact quasi-separated endpoint in the module comment is not present here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QuasiCoherent/Coherator/AffinePushforwardLeray.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 21 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.containsZero_rightAcyclic_modulePushforward`, `AlgebraicGeometry.isIso_derivedPushforwardUnit_app_of_rightAcyclic_of_quasiCompact`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
