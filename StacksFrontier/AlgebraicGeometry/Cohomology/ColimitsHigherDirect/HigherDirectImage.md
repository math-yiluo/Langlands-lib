# Higher direct images of abelian sheaves commute with direct sums

Module `StacksFrontier.AlgebraicGeometry.Cohomology.ColimitsHigherDirect.HigherDirectImage`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-compact and quasi-separated morphism of schemes `f : X ⟶ S`, the instance `higherDirectImage_preservesColimitsOfShape_discrete` shows that its `p`-th higher direct image on sheaves of abelian groups, the `p`-th right derived functor of `TopCat.Sheaf.pushforward AddCommGrpCat f.base`, commutes with direct sums indexed by any type `α : Type u`, for every `p : ℕ`. The instance `pushforwardAbelianSheaf_additive` makes the pushforward additive.

By Tag 0H7A (`preservesColimit_higherDirectImage_of_isBasis`) it suffices to check cohomology over the inverse images of the affine opens of `S`. Such inverse images are quasi-compact and quasi-separated, and have a basis of compact opens whose pairwise intersections are compact. On each inverse image the proof regards abelian sheaves as sheaves of modules over the constant sheaf of rings `ULift ℤ` and uses the direct-sum property of module-sheaf cohomology (`preservesColimitsOfShape_discrete_Hfunctor`). The conversion and the restriction to the open preserve colimits of every small shape; the comparisons of Tag 03FD and Tag 01E1 (`cohomologyOverNatIsoRestriction`) transfer the result back to abelian sheaves.

A direct sum is not a filtered colimit, so this is not a case of Tag 07TB. The module docstring also announces that higher direct images preserve filtered colimits; that theorem is not in this file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 I 3.1.3 | `integerPresheaf` | special case |
| SGA | 4 IV 11.1.5 | `integerRingSheaf` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Cohomology/ColimitsHigherDirect/HigherDirectImage.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 18 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.SchemeColimits.abelianSheafToIntegerModule_preservesFilteredColimits`, `Stacks.Cohomology.SchemeColimits.higherDirectImage_preservesFilteredColimits`, `Stacks.Cohomology.SchemeColimits.moduleToSheaf_preservesFilteredColimits`, `Stacks.Cohomology.SchemeColimits.restMod_preservesFilteredColimits`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
