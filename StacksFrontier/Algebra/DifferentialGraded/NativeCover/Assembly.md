# Assembling a surjective dg cover with cocycle lifting

Module `StacksFrontier.Algebra.DifferentialGraded.NativeCover.Assembly`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The theorem `DifferentialGraded.NativeCover.cover_combine` takes a surjective cover sitting in an admissible short exact sequence whose ends are direct sums of shifts, and a cover by shifts that is surjective on homogeneous cocycles. The map from their binary product is the sum of the two cover maps. The two factors independently supply surjectivity and lifts of cocycles. The submodule in the sequence is unchanged, and the quotient becomes the product of the old quotient with the cocycle cover, still isomorphic to a direct sum of shifts. Admissibility is preserved by taking the induced graded splitting.

The file translates between the presentation with explicit carrier and grading parameters and the bundled lawful differential graded algebra and module presentation of `Stacks.DifferentialGraded` (`Native.algebra`, `Native.module`, `Native.ofModule`, `Native.ofHom`, `Native.ofAdmissibleSES`, `Native.ofIsDirectSumOfShifts`). In the latter, `DifferentialGraded.NativeCover.exists_native_cover` (Tag 09KN) constructs an admissible short exact sequence with ends isomorphic to direct sums of shifts and a cover that is surjective, surjective in each degree, and surjective on homogeneous cocycles in each degree. The ring, algebra, and target module can have independent universes; the cover and the indexing types can be taken in the maximum of the algebra and target-module universes. This is a single cover step, not a resolution. The module docstring also lists the cover stated in the presentation with explicit carrier and grading parameters as a separate result; it is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/NativeCover/Assembly.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 19 are kept. The 1 left out are not needed by the results for which the extract is made: `DifferentialGraded.NativeCover.exists_dgModule_surjective_cover`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
