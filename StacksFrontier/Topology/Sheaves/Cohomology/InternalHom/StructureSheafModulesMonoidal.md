# The tensor structure on modules over a sheaf of rings on a space

Module `StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.StructureSheafModulesMonoidal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space with a sheaf of commutative rings 𝒪_X (`Rc`), all in universe u, such that abelian sheaves on the opens of X have sheafification and satisfy `WEqualsLocallyBijective`. The file gives names to four structures on Mod(𝒪_X), spelled `StructureSheafModules Rc`, all with tensor product ⊗_{𝒪_X}:

- `monoidalSpace'`: the monoidal category structure;
- `symmetricSpace'`: its symmetry;
- `monoidalPreadditiveSpace'`: bilinearity of ⊗ on morphisms;
- `monoidalClosedSpace'`: the monoidal closed structure.

Each is the corresponding general structure on sheaves of modules over a site (`SheafOfModules.monoidalCategorySheafTensor` and its companions) at the open-cover topology of X.

The four are declared as `local instance`, so they are instances only inside this file. Elsewhere they are ordinary named definitions, to be switched on with `attribute [local instance]` where instance search does not find them.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/StructureSheafModulesMonoidal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
