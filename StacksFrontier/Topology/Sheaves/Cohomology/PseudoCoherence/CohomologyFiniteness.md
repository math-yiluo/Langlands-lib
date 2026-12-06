# A direct summand of a finite free module is a retract of a free module

Module `StacksFrontier.Topology.Sheaves.Cohomology.PseudoCoherence.CohomologyFiniteness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space whose space, rings and modules share one universe u. `exists_retract_free` proves that an 𝒪_X-module M that is a direct summand of a finite free module 𝒪_X^{⊕n} (`IsDirectSummandOfFiniteFree M`) is a retract of Mathlib's free sheaf of modules `SheafOfModules.free` on the index type `ULift (Fin n)` for some n. The proof composes the retraction onto 𝒪_X^{⊕n}, a biproduct indexed by `Fin n`, with the isomorphism `finiteFreeIsoFree` of an imported file between 𝒪_X^{⊕n} and that free module.

The module docstring is about the finiteness of the top cohomology sheaves of a pseudo-coherent complex (Tag 08DN) and announces results for it that are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/PseudoCoherence/CohomologyFiniteness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 1 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSpace.coversTop_of_mem`, `AlgebraicGeometry.RingedSpace.nonempty_isColimit_cokernelCofork_homologyπ`, `AlgebraicGeometry.RingedSpace.overEquivRestrictedUnitIso`, `AlgebraicGeometry.RingedSpace.overEquivRestrictedUnitModuleIso`, `AlgebraicGeometry.RingedSpace.restrictHomologyIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
