# Normalized twisted inverse image at the closed point

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.ClosedPointNormalizedDualizing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a Cohen–Macaulay Noetherian local ring, with residue field κ, and let ω be an A-module which in some degree forms a dualizing complex. The twisted inverse image along Spec κ → Spec A of the derived sheaf associated to ω placed in degree −dim A is isomorphic to the structure sheaf of Spec κ placed in degree zero (`nonempty_twistedInverseImage_residuePoint_derivedTilde_iso_single`).

The proof compares twisted inverse image with derived Hom from κ, then uses the concentration and identification of that derived Hom for the normalized dualizing module. A specialization, `RationalSingularitySituation.nonempty_twistedInverseImage_residuePoint_iso_single`, supplies Cohen–Macaulayness from the rational surface singularity situation.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/ClosedPointNormalizedDualizing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
