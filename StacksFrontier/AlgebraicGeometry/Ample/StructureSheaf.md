# Nonvanishing for the structure sheaf and under isomorphisms

Module `StacksFrontier.AlgebraicGeometry.Ample.StructureSheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a ringed space with local stalk rings, a global section of the structure sheaf, viewed as a module, is nonvanishing exactly where its ring germ is a unit (`Stacks.SheafOfModules.mem_nonvanishingLocus_unit_iff`). Its nonvanishing locus is therefore the basic open of that function (`nonvanishingLocus_unit_eq_basicOpen`). The stalk comparison identifies the module germ with its coefficient on the unit, and the maximal-ideal multiple with the maximal ideal in the ring.

On the same ringed space, for any isomorphism of module sheaves, a global section and its image have the same nonvanishing locus (`nonvanishingLocus_sectionsMap`): the stalk linear equivalence preserves the submodule cut out by multiplying by the maximal ideal. The comparison does not require the module sheaves to be invertible. The unit section and the ampleness consequences for affine schemes announced in the module docstring are not in this file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 5.5.2 | `nonvanishingLocus_unit_eq_basicOpen` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Ample/StructureSheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 6 are kept. The 8 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Modules.exists_isAmple_of_isAffine`, `AlgebraicGeometry.Scheme.Modules.isAffineOpen_nonvanishingOpen_unit`, `AlgebraicGeometry.Scheme.Modules.isAmple_unit`, `AlgebraicGeometry.Scheme.Modules.isInvertible_unit`, `AlgebraicGeometry.Scheme.Modules.nonvanishingOpen_unit_eq_basicOpen`, `Stacks.SheafOfModules.nonvanishingLocus_unitSections`, `Stacks.SheafOfModules.unitSections`, `Stacks.SheafOfModules.unitSections_eval`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's 2 others belong to declarations left out.
