# Bounded tensor–Hom comparison on complexes

Module `StacksFrontier.Homology.HomComplex.Evaluation.TensorHom.BoundedTheta`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For cochain complexes of modules over a commutative ring, `isIso_theta_of_boundedBelow` shows that the chain map θ:K⊗Hom(M,L)→Hom(M,K⊗L) (`Stacks.HomComplex.TensorHomComparison.theta`) is an isomorphism if K and L are strictly bounded below and M is strictly bounded above with finite projective terms; no flatness is assumed. For a fixed degree the bounds cut the contributing K-degrees down to a finite interval. Termwise finite projectivity identifies tensoring with each Hom component with the corresponding Hom into a tensor, and the finite projections and inclusions assemble the inverse.

In any preadditive category, for P strictly ≤ d and L strictly ≥ b, evaluation identifies the degree-n cochains from P to L with the product of the Hom groups P^p ⟶ L^(p+n) for p in [b−n, d] (`bijective_cochain_evaluation`); in an R-linear category this is the linear equivalence `cochainEvaluationLinearEquiv`.

`isIso_diagonal_of_iso` transports invertibility of the derived tensor–Hom diagonal along isomorphisms of the three objects of D(R). Private lemmas give the retract and duality reductions used in the perfect cases. The module docstring also announces the reduction of the diagonal to a quasi-isomorphism of θ on representatives; that is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/BoundedTheta.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 38 declarations of the source file 32 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.DerivedTensorHomDiagonal.bijective_lTensorHomToHomLTensor`, `Stacks.DerivedTensorHomDiagonal.isIso_app_of_mem_triangEnvelope`, `Stacks.DerivedTensorHomDiagonal.isIso_diagonal_of_quasiIso_theta`, `Stacks.DerivedTensorHomDiagonal.isStrictlyGE_homComplex`, `Stacks.DerivedTensorHomDiagonal.nonempty_tensorHom_model_isos`, `Stacks.DerivedTensorHomDiagonal.tensorIsoOfKFlatLeft_naturality`.
- 8 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
