# Commutativity of the stalk ring of a presheaf of commutative rings

Module `StacksFrontier.Topology.Sheaves.Modules.StalkTensor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space and R a presheaf of commutative rings on X, in one universe u. Forgetting to rings and taking the stalk at x in the category of rings gives a ring Rₓ, which a priori only carries a `Ring` instance.

The instance `commRing_stalk R x` makes this ring commutative. Commutativity is transported along the ring isomorphism `SemilinearStalk.commStalkRingEquiv` with the stalk computed in commutative rings, which comes from the forgetful functor preserving these colimits. The instance `commRing_stalk_ringSheaf` specializes it to a sheaf of commutative rings R on the opens of X, for the stalk of the underlying sheaf of rings `Stacks.SheafOfModules.Tensor.ringSheaf R` that the sheafified tensor product of an imported file works over.

The module docstring also announces a definitional comparison of two tensor products of sheaves of modules on a ringed space, which this file does not contain. It cites Tags 01CA and 01CB.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Modules/StalkTensor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `StacksDraft.StalkTensor.tensorSheaf_eq_sheafTensor`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
