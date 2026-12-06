# Limits and Grothendieck properties of coefficient modules

Module `StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleModuleDerivedFunctors`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ring Λ, `moduleCat_hasLimitsOfSize` gives limits of shapes with objects in universe u in the category of Λ-modules with carriers in universe s, whenever u ≤ s (`UnivLE.{u, s}`); it is a theorem, used as a local instance. The instance `moduleCat_ab5` proves that filtered colimits are exact (AB5) in any universe, computing them on underlying abelian groups. With Λ small in the carrier universe, the instance `moduleCat_isGrothendieckAbelian` makes Λ-modules a Grothendieck abelian category: AB5 holds and a shrunk copy of Λ is a separator.

The sheaves of Λ-modules on the small étale site, the functors between them and their derived functors that the module docstring announces are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/EtaleCohomology/SmallEtaleModuleDerivedFunctors.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 3 are kept. The 18 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
