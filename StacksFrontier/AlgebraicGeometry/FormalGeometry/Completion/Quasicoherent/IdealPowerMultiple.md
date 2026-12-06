# Ideal-power multiples as images

Module `StacksFrontier.AlgebraicGeometry.FormalGeometry.Completion.Quasicoherent.IdealPowerMultiple`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme X and a map of quasi-coherent modules, `Stacks.Algebraization.isQuasicoherent_image` gives quasi-coherence of its categorical image by identifying it with the kernel of the cokernel map. For ideal sheaf data I and quasi-coherent F, `Stacks.Algebraization.idealPowerMultiple_isQuasicoherent` proves that IⁿF is quasi-coherent. The kernel sheaf defining Iⁿ is quasi-coherent; its tensor product with F maps to F by multiplication. Its image equals the ideal-power multiple: each generator on an affine open is a multiplication image and all local multiplication images lie in the multiple by restriction to affine opens. Quasi-coherence follows from the tensor and image results.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalGeometry/Completion/Quasicoherent/IdealPowerMultiple.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Algebraization.sectionsModuleΓPresheaf`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
