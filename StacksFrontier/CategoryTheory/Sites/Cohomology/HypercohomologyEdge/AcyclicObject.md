# Projections and products of lower truncations

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.HypercohomologyEdge.AcyclicObject`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`truncGEπ_comp_truncGETower_map`: for `K` in the derived category of an abelian category, the truncation map `K ⟶ τ_{≥ -j}K` followed by any transition map `τ_{≥ -j}K ⟶ τ_{≥ -k}K` of `Stacks.DerivedLimit.truncGETower` is the truncation map `K ⟶ τ_{≥ -k}K`. The proof reduces to successive transitions and the composition identity for truncation maps.

`hasProduct_truncGETower`: for a ringed site `(C, O)` with sheafification for abelian groups and enough injectives in `SheafOfModules O`, the terms of the truncation tower of any `K` in the derived category of `O`-modules have a product. It comes from the existence of derived limits of towers whose `n`-th term is `≥ -n`.

The module docstring also announces the edge isomorphism of Tag 0BKZ and the eventual constancy of hypercohomology along the tower; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/HypercohomologyEdge/AcyclicObject.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.HypercohomologyEdge.isEventuallyConstantTo_truncGETower_derivedSections`, `Stacks.Cohomology.HypercohomologyEdge.isIso_hypercohomologyEdge_app_of_acyclic_cover`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
