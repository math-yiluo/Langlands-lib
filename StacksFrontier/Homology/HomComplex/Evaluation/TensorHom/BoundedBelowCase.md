# Derived tensor–Hom comparison on bounded-below models

Module `StacksFrontier.Homology.HomComplex.Evaluation.TensorHom.BoundedBelowCase`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For cochain complexes of modules over a commutative ring, `chainHomFunctor L` is M ↦ Hom(L,M), and `chainHomEquiv` turns an isomorphism of Hom complexes Hom(A,B) ≅ Hom(A',B') into a bijection (A ⟶ B) ≃ (A' ⟶ B') through degree-zero cocycles (`chainHomMap`). Applied to the currying isomorphism it gives `chainTensorHomEquiv`, (K ⟶ Hom(L,M)) ≃ (K ⊗ L ⟶ M), sending x ⊗ y to φ(x)(y) (`chainTensorHomEquiv_apply`). The tensor–Hom adjunction of complexes is built from it, and an explicit transpose calculation identifies the chain map used for the tensor–Hom diagonal.

The theorem `isIso_diagonal_of_projective_quasiIso_theta` shows that the derived diagonal is invertible at the classes of K,L,M when K is K-flat, M is bounded above with projective terms, and the chain-level tensor–Hom comparison is a quasi-isomorphism. A private theorem obtains such models, with the comparison even an isomorphism, and so invertibility of the diagonal, when M is pseudo-coherent, L is cohomologically bounded below, and K has a lower Tor-amplitude bound. This is the bounded-below case, not the perfect cases of the diagonal theorem. The module docstring also announces triangulatedness of the derived tensor and Hom functors in each variable; that is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/BoundedBelowCase.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 15 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.DerivedTensorHomDiagonal.exists_homFunctor_isTriangulated`, `Stacks.DerivedTensorHomDiagonal.exists_isTriangulated_of_iso`, `Stacks.DerivedTensorHomDiagonal.exists_tensorFunctorLeft_isTriangulated`, `Stacks.DerivedTensorHomDiagonal.exists_tensorFunctor_isTriangulated`, `Stacks.DerivedTensorHomDiagonal.homComparison_inv_naturality`, `Stacks.DerivedTensorHomDiagonal.postcomp_comp`, `Stacks.DerivedTensorHomDiagonal.postcomp_eq_homCxMap`, `Stacks.DerivedTensorHomDiagonal.tensorHomAdjunction`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
