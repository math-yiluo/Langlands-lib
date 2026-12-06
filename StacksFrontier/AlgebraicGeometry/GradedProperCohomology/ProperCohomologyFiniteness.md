# Proper cohomology finiteness and a graded comparison

Module `StacksFrontier.AlgebraicGeometry.GradedProperCohomology.ProperCohomologyFiniteness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The theorem `tag02O6` gives finiteness over R of every cohomology module of a coherent sheaf on a scheme proper over Spec R, for R Noetherian. It transports known finiteness over the global functions of Spec R along the spectrum sections isomorphism.

For a finite-type graded algebra B over a Noetherian ring A, `moduleFinite_gradedCohomologySum` deduces finiteness of the direct sum of homogeneous cohomologies as a B-module, given a B-linear equivalence with the cohomology of a coherent module on a scheme proper over Spec B. The statement also takes a proper `f : X ⟶ Spec A` and asks that the pieces of F be quasi-coherent and F of finite type; these hypotheses are not used in the proof, which uses Noetherianity of B and the preceding result. The B-module structure and the comparison are inputs; the file does not construct them or prove uniform twist vanishing.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GradedProperCohomology/ProperCohomologyFiniteness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
