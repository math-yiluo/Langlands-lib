# Internal Hom preserves admissible short exact sequences

Module `StacksFrontier.Algebra.DifferentialGraded.Module.InternalHomExact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A, B be DG algebras over a commutative ring R and fix a right differential graded B-module N with a compatible left A-action; the algebras and all modules lie in the universe of R. The internal Hom functor Hom^•_B(N, −), as a DG functor (`DifferentialGradedModule.homDGFunctor`), acts by postcomposition on graded maps of degree zero (`homPostcompGradedHom`) as well as on differential graded module homomorphisms (`homPostcompHom`). An admissible short exact sequence f, g is equipped with graded splitting maps s, π, so applying postcomposition to those splittings makes sense without asking that the splittings commute with the differential.

The identities for the original splitting, including f π + s g = 1 (`CompatibleSplittings.comp_add_comp`), transport by preservation of composition, addition and identities on homogeneous maps. The resulting section and retraction establish exactness and admissibility of the image in `isAdmissibleShortExact_homPostcomp`, which takes compatible splittings of the original sequence as an argument; `compatibleSplittings_homPostcomp` packages the transported splittings. The module docstring also says that the connecting morphism of the image is the image of the original one; that is not proved in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/InternalHomExact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
