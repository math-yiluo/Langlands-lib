# The lattice of subsheaves of modules

Module `StacksFrontier.AlgebraicGeometry.Modules.SubmoduleCompleteLattice`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a module M on a scheme X, `AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice` gives the complete lattice on subsheaves of 𝒪_X-modules of M, by viewing M as a sheaf of modules over the structure sheaf and using its submodule lattice. The order is inclusion. It is a definition, not a global instance: a file that needs it declares it as a local instance.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/SubmoduleCompleteLattice.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
