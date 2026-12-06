# Colimits and the universe lift of module sheaves

Module `StacksFrontier.AlgebraicGeometry.Topologies.UliftForPresentationColimits`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`uliftForPresentationFunctorCompToSheafIso` identifies the underlying abelian sheaf of a universe-lifted module sheaf with the abelian sheaf obtained by lifting its values. `preservesColimitsOfShape_uliftForPresentationFunctor` proves preservation of colimits of shape `K` by the module lift, assuming weak sheafification and the locally bijective characterization at both universes. It further assumes that colimits of shape `K` exist in the original abelian presheaves, in abelian groups at both universes, and in the lifted module sheaves, and the two forgetful functors to abelian sheaves preserve them. The proof uses preservation by postcomposition with the abelian-group lift and reflection by the forgetful functor in the lifted universe.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Topologies/UliftForPresentationColimits.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
