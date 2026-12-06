# Admissible short exactness from a split graded inclusion

Module `StacksFrontier.Algebra.DifferentialGraded.Module.AdmissibleCriterion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For right DG modules over a DG algebra with commutative base, suppose f : K ⟶ L has a graded retraction r, and g : L ⟶ N is surjective with ker(g) = im(f). Then `DifferentialGradedModule.isAdmissibleShortExact_of_ker_eq_range` proves that f and g form an admissible short exact sequence.

The map x ↦ x−f(r(x)) annihilates ker(g) and descends to a section of g. This section respects the right action by the corresponding identities for f and r and preserves degree because homogeneous elements of N have homogeneous preimages under g. It need not preserve the differential. N is an arbitrary specified quotient in the statement.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/AdmissibleCriterion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
