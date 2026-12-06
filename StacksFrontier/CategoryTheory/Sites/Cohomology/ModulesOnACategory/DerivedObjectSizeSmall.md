# A small family of bounded-size derived objects

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.ModulesOnACategory.DerivedObjectSizeSmall`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The section size of a complex, `complexSectionSize`, counts all its sections across objects and degrees. Derived size, `derivedObjectSize`, is the least section size among representatives; it depends only on the isomorphism class (`derivedObjectSize_of_iso`) and is attained (`exists_representative_of_derivedObjectSize`). For a cardinal κ, `exists_small_family_of_derivedObjectSize_le` gives a family of derived objects of size at most κ, indexed by a type in the module universe, meeting every isomorphism class of objects of size at most κ. Each term of a bounded representative is presented as a quotient of `sectionBoundObject`, a sum of free representable modules with a bounded generator index (`exists_epi_sectionBoundObject`). Quotients are indexed by subobjects, and presheaves of modules are Grothendieck abelian (`isGrothendieckAbelian_presheafOfModules`), hence well powered; adding differential maps and complex equations (`BoundedComplexIndex`, `exists_boundedComplexIndex_iso`) still leaves a small index. The family is not claimed to be without isomorphic repetitions.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 I 3.1.1 | `isGrothendieckAbelian_presheafOfModules` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/DerivedObjectSizeSmall.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
