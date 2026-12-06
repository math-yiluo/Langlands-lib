# Bijective maps of differential graded modules are isomorphisms

Module `StacksFrontier.Algebra.DifferentialGraded.Module.Bijective`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For right differential graded modules over a differential graded algebra over a commutative ring, `DifferentialGradedModule.homogeneousProj` projects onto one degree via the direct-sum decomposition. An element is homogeneous in a given degree exactly when its projection to that degree equals itself (`mem_grading_iff_homogeneousProj`). The lemma `Hom.homogeneousProj_comm` shows that every differential graded homomorphism commutes with projection. Hence an injective homomorphism detects homogeneity (`Hom.mem_grading_of_injective`), while a surjective one is surjective on each homogeneous piece (`Hom.exists_mem_grading_of_surjective`), by projecting any preimage.

If the underlying map of `f` is bijective, `Hom.invLinearMap` is its linear inverse. Detection of homogeneity proves that it preserves the grading. Applying `f` reduces compatibility with the right action and differential to the corresponding properties of `f`. This gives `Hom.inverse` and the bundled isomorphism `Hom.isoOfBijective`. The module docstring also announces the statement as an `IsIso` lemma for arrows `M ⟶ N`; that lemma is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/Bijective.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 12 are kept. The 1 left out are not needed by the results for which the extract is made: `DifferentialGradedModule.isIso_of_bijective`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
