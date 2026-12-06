# The stalkwise side of the stalk criterion for K-flatness

Module `StacksFrontier.Topology.Sheaves.Modules.StalkKFlat`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space and R a sheaf of commutative rings on the opens of X, all in one universe u. Sheaves of R-modules are taken over the underlying sheaf of rings `Stacks.SheafOfModules.Tensor.ringSheaf R`.

`stalkComplex R x K` is, for a cochain complex K of sheaves of R-modules indexed by ℤ and a point x, the complex Kₓ of Rₓ-modules obtained by applying the stalk functor at x in each degree. The stalk ring is the stalk of the underlying sheaf of rings, commutative by an imported instance.

`KFlatStalkwise R K` is the proposition that Kₓ is K-flat for every x ∈ X, in the sense of `CochainComplex.StacksKFlat` (Tag 06XZ): M ⊗ Kₓ is acyclic for every acyclic complex M of Rₓ-modules. It is the right-hand side of the stalk criterion for K-flatness (Tag 06YB), which the file does not prove.

Fixing all universes to u is what lets both definitions elaborate. The module docstring also lists the construction of a ringed space from R and two comparison results, none of which this file contains.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Modules/StalkKFlat.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.SheafOfModules.structureSheafRing_ringedSpaceOfSheaf`, `CochainComplex.kFlat_iff_kFlatBifunctor`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
