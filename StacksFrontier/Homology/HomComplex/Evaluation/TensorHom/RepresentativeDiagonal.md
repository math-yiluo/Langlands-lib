# The tensor–Hom diagonal on representative complexes

Module `StacksFrontier.Homology.HomComplex.Evaluation.TensorHom.RepresentativeDiagonal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For complexes of modules over a commutative ring, the file compares derived currying and composition with their chain-level versions on K-flat and K-injective representatives (`currying_inv_comparison`, `composition_map_comparison_of_kFlat`, `composition_pair_comparison`), tracking the Hom model isomorphisms and the tensor comparison `tensorLeftIso`, Q(K)⊗ᴸQ(L) ≅ Q(K⊗L) for K K-flat. In particular, `diagonal_injective_model` computes the derived diagonal on K-flat tensor and Hom-source representatives with K-injective targets, after postcomposition with a map into the comparison target. The result is the image of the chain map θ followed by the indicated chain Hom map and model comparisons.

A private lemma computes the diagonal for a bounded-above termwise projective Hom source and a K-flat tensor factor. It conjugates the chain tensor–Hom map by the corresponding projective Hom and K-flat tensor comparisons. These are formulas for the diagonal, not a claim that it is invertible without additional hypotheses. The module docstring also names a formula on K-flat and K-injective representatives that is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/RepresentativeDiagonal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 25 declarations of the source file 22 are kept. The 3 left out are not needed by the results for which the extract is made: `StacksDraft.DerivedHom.DerivedInternalHom.Model.coevaluation_comparison`, `StacksDraft.DerivedHom.DerivedInternalHom.Model.composition_comparison`, `StacksDraft.DerivedHom.DerivedInternalHom.Model.diagonal_comparison`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
