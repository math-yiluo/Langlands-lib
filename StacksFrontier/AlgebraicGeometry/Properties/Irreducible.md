# Affine criteria for irreducibility

Module `StacksFrontier.AlgebraicGeometry.Properties.Irreducible`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`irreducibleSpace_tfae` gives three equivalent conditions: the scheme is irreducible; it has a nonempty affine open cover by irreducible opens meeting pairwise; and it is nonempty with every nonempty affine open irreducible. From an irreducible scheme the conditions hold by restriction to nonempty opens. Conversely, irreducible members of a cover with pairwise intersections make any two nonempty opens meet. For the test on all affine opens, if two nonempty opens were disjoint, one could take nonempty affine opens inside them; their disjoint union would be an affine open that is not irreducible. The two equivalences are also stated separately as `irreducibleSpace_iff_exists_isAffineOpen_cover` and `irreducibleSpace_iff_forall_isAffineOpen`; without the nonemptiness of X, the affine test gives `PreirreducibleSpace X` (`preirreducibleSpace_of_forall_isAffineOpen`).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01OM](https://stacks.math.columbia.edu/tag/01OM) | `irreducibleSpace_tfae` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Properties/Irreducible.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
