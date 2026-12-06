# Sections of a direct sum on a quasi-compact site object

Module `StacksFrontier.AlgebraicGeometry.Constructions.DirectSumQuasiCompactSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a family of sheaves of modules on a site with the indicated sheafification and local-bijectivity hypotheses, `bijective_sheafifyUnit_directSum_app` says that on a quasi-compact object the sheafification unit of their presheaf direct sum is bijective on sections. Thus sections of the sheaf coproduct there are the direct sum of sections, even for an infinite family; the index type lives in `Type`.

Each summand already is a sheaf, so the sheafification unit of a summand is a bijection on each object. `unitDirectSum` assembles these bijections on the objectwise direct sums, with inverse given summandwise. The sheafified coproduct is a colimit cofan by preservation of colimits under sheafification. The canonical coproduct sections map over a quasi-compact object is bijective and agrees on generators with the sheafification unit after the summand comparisons; hence the unit is bijective.

For a graded algebra sheaf with commutative homogeneous multiplication on a scheme, `bijective_totalUnit_of_isAffineOpen` applies this over an affine open to the homogeneous pieces. `totalSectionsRingEquiv` upgrades this bijective ring map to a ring isomorphism between the section ring of the ungraded realization and the direct sum of the homogeneous sections.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/DirectSumQuasiCompactSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 14 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.DirectSumSections.unitEquiv_apply`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
