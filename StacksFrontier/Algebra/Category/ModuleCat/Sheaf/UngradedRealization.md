# Ungraded realization of a graded algebra as a ring sheaf

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.UngradedRealization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a graded algebra of presheaves of modules whose degree monoid ι lies in `Type` and has decidable equality, and assume sheafification of ring-valued presheaves exists (`HasSheafify J RingCat`). `Stacks.GradedAlgebra.totalSheaf` sheafifies the ring presheaf obtained by taking the direct sum of the pieces on each object. `toTotalSheaf` is the unit, `totalUnit` its ring map on sections, and `inclSheaf` sends a homogeneous section into the realization by the direct-sum inclusion and that unit. The unit is natural for restriction (`totalUnit_naturality`), so the homogeneous inclusion commutes with restriction; since the unit is a ring map, the inclusion preserves zero, addition within a degree, graded multiplication, and the degree-zero unit.

Assuming ring-valued weak equivalences are locally bijective, the unit is locally injective and surjective. With the additional sheaf-composition hypothesis for forgetting rings to sets, `mul_comm_totalSheaf` transfers sectionwise commutativity from the presheaf to the realization: lift both sections on the intersection of their covering sieves and use separatedness.

`structureHom` defines the presheaf structure map r ↦ r·1; `structureSheafHom` composes it with the unit. These maps require equal coefficient and module universes, unlike `totalSheaf`. For an integer-graded module-sheaf algebra, `SheafOfModules.GradedAlgebra.ungradedSheaf` and `ungradedStructureMap` give the ring sheaf and its structure map; `ungradedIncl` has the same multiplication and unit formulas. The module docstring also lists the structure map over a single object, the lift out of `totalSheaf` determined by a morphism of presheaves of rings, centrality of the structure map and the tensor, exterior and symmetric ring sheaves; they are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/UngradedRealization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 47 declarations of the source file 22 are kept. The 25 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
