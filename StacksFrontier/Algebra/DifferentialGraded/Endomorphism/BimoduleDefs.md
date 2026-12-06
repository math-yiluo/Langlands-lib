# Differential graded bimodules and homomorphisms

Module `StacksFrontier.Algebra.DifferentialGraded.Endomorphism.BimoduleDefs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For DG algebras A and B over a commutative ring, `DifferentialGraded.Bimodule A B` consists of a right DG B-module and a compatible left DG A-action on its underlying cochain complex. The compatibility means that multiplication by each homogeneous element of A is right B-linear.

A `Bimodule.Hom` is a right DG B-module homomorphism commuting with the left action on homogeneous elements. Its identity and composition are inherited from the right module maps; left compatibility of a composite follows by applying the two compatibilities in order. The category laws of the instance `Bimodule.instCategory` hold by extensionality on the underlying maps.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0FQH](https://stacks.math.columbia.edu/tag/0FQH) | `Bimodule` | (3): a differential graded `(A, B)`-bimodule, presented as in Tag 0FQI by a right differential graded `B`-module together with a left differential graded `A`-action on its underlying complex whose homogeneous multiplications are right `B`-linear; the grading, the differential and the two Leibniz rules are those of the right module and of the left action. |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Endomorphism/BimoduleDefs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
