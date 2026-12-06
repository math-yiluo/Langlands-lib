# Pullback preserves quasi-coherence

Module `StacksFrontier.AlgebraicGeometry.Properties.ExtendFiniteType.IdealSheafOfHomComap`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The instance `isQuasicoherent_modulesPullbackObj` shows that the pullback of a quasi-coherent module sheaf along any scheme morphism is quasi-coherent. It applies the result on the underlying ringed spaces to the scheme's pullback functor. The module docstring announces the computation of the inverse image of the image ideal sheaf of a morphism to the structure sheaf, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Properties/ExtendFiniteType/IdealSheafOfHomComap.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 1 are kept. The 7 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.comap_idealSheafDataOfHom`, `AlgebraicGeometry.comap_idealSheafDataOfHom_eq_idealSheafDataOfHom_pullback`, `AlgebraicGeometry.ideal_comap_idealSheafDataOfHom`, `AlgebraicGeometry.pullbackStructureHom`, `AlgebraicGeometry.structureAppₗ_pullbackStructureHom`, `AlgebraicGeometry.structureUnitToPushforward`, `AlgebraicGeometry.structureUnitToPushforward_app`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
