# Passing from a coarser topology to a finer one

Module `StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentCoarsening`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For J' ≤ J on the same category, `Sheaf.ofLE` and `SheafOfModules.ofLE` regard a finer-topology sheaf as a coarser-topology sheaf without changing its underlying presheaf. The module functor is fully faithful. When J has weak sheafification of abelian presheaves and its inverted maps are the locally bijective ones, `sheafifyOfLEAdjunction` gives it the left adjoint `sheafifyOfLE`, with the counit isomorphism `sheafifyOfLEObjOfLEIso` on already finer sheaves.

`HasGlobalPresentation.of_functor` transports a global presentation along a functor in the lifted categories preserving colimits and zero morphisms and carrying the lifted unit and presented module to their counterparts. It preserves the two free coproducts and the presenting cokernel diagram. `HasGlobalPresentation.of_coarser` applies this to finer sheafification, with weak sheafification and the locally bijective characterization in the lifted universe.

`IsQuasicoherentOnSite.of_coarser` applies the presentation transfer on slices, assuming both sheafification conditions there. A covering sieve for J' is covering for J, so its same local objects suffice. This is only the direction from coarser to finer topology. The variant with the sheafification hypotheses discharged, announced in the module docstring, is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Topologies/QuasicoherentCoarsening.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 18 are kept. The 6 left out are not needed by the results for which the extract is made: `CategoryTheory.Sheaf.over_ofLE`, `SheafOfModules.isQuasicoherentOnSite_of_coarser`, `SheafOfModules.ofLE_comp_forget`, `SheafOfModules.ofLE_obj_unit`, `SheafOfModules.over_ofLE_obj`, `SheafOfModules.uliftForPresentation_ofLE_obj`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `CategoryTheory.Limits.isColimitCofanMkOfIso` is `CategoryTheory.Limits.stacksIsColimitCofanMkOfIso` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
