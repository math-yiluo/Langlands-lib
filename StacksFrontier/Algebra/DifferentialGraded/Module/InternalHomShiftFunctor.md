# Naturality of the target-shift comparison for internal Hom

Module `StacksFrontier.Algebra.DifferentialGraded.Module.InternalHomShiftFunctor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For differential graded algebras A, B over a commutative ring R and a differential graded B-module N with an A-B-bimodule structure, all in the universe of R, `DifferentialGradedModule.homPresentationShiftIso_naturality` shows that the sign-free isomorphism `homPresentationShiftIso` between Hom^•_B(N, P)[k] and Hom^•_B(N, P[k]) is natural in P. On homogeneous inputs both routes around the square postcompose the same homogeneous map with the target homomorphism. The proof uses the characterization of the shift comparison on values, not uniqueness for a single fixed pair of presentations.

`homModuleFunctorShiftIso` assembles this into a natural isomorphism of functors on differential graded modules for each fixed shift k. The homotopy-level internal Hom is identified with the descent of that functor, and the homotopy quotient commutes with shift. Transport across those identifications gives `homHomotopyCategoryFunctorShiftRestrictedIso`, and lifting it through the quotient with `CategoryTheory.Quotient.natIsoLift` gives `homHomotopyCategoryFunctorShiftIso` on the homotopy categories. The file proves no coherence of these isomorphisms across distinct shifts.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/InternalHomShiftFunctor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
