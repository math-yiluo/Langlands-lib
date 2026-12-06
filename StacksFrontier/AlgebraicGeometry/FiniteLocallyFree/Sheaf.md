# Finite local freeness of a sheaf of modules is pointwise

Module `StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Sheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A sheaf of modules on a scheme can be called finite locally free in two ways: through one global datum, a cover of the space with a finite free presentation over each member (`SheafOfModules.IsFiniteLocallyFree`), or pointwise, every point having an open neighbourhood on which the sheaf is isomorphic to a free sheaf on a finite type (`Scheme.Modules.IsFiniteLocallyFree`). The file proves that they agree.

- `SheafOfModules.IsFiniteLocallyFree.of_iso`: the global form depends only on the isomorphism class, keeping the index types.
- `Scheme.Modules.isFiniteLocallyFree_iff`: the pointwise and the global forms are equivalent.

From the global datum, a member of the cover through the point gives the neighbourhood, its presentation being transported across `Scheme.Modules.overEquiv`. Conversely, a neighbourhood is chosen for each point, giving a cover indexed by the points, and the private `exists_generatingSections_of_restrict_iso` reads a finite free presentation off each isomorphism with a free sheaf.

The quasi-coherence of the structure sheaf, listed among the main results in the module docstring, is not in this file.

Reference: Tag 01C6.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FiniteLocallyFree/Sheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
