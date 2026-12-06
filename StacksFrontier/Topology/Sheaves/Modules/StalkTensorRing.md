# Comparing the two stalk actions on a module stalk

Module `StacksFrontier.Topology.Sheaves.Modules.StalkTensorRing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space, R a presheaf of commutative rings on X and M a presheaf of modules over the underlying presheaf of rings of R, all in one universe u. The stalk Mₓ, taken in abelian groups, carries two actions: one of the stalk of R computed in commutative rings, and one of the stalk computed after forgetting to rings.

`commStalk_smul_eq` says that the two actions agree through the ring isomorphism `SemilinearStalk.commStalkRingEquiv` between these stalks: for s in the ring-valued stalk and m ∈ Mₓ, the image of s acts on m as s does. It is `SemilinearStalk.comm_smul_eq` from an imported file, restated here.

The module docstring also lists the same comparison on germs, which this file does not contain. It cites Tags 01CB and 06YB.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Modules/StalkTensorRing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.SheafOfModules.commStalk_smul_germ`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
