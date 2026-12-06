# Comparing Čech homology with its bounded-below derived version

Module `StacksFrontier.AlgebraicGeometry.ProjectiveCohomology.CechVanishing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a sheaf of rings on a topological space X whose category of module sheaves has enough injectives. For an open U identified with the union of the Uᵢ and any R-module sheaf F, `cechPlusHomologyIso` identifies the homology in degree p of the bounded-below derived image of the Čech complex with homology in natural degree p of the ordinary Čech complex. The proof factors derived homology through the quotient functor and uses the homology comparison for extension from nonnegative integer degrees. This is a change of model and indexing, not an acyclicity theorem. The module docstring also announces the vanishing form of Tag 01XD (cohomology over U vanishes in a degree exactly when the Čech homology does); it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveCohomology/CechVanishing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.CechVanishing.isZero_Hgroup_iff_isZero_cechHomology`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
