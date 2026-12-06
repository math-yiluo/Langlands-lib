# Evaluation morphism of internal Hom complexes

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.EvaluationMorphism`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The morphism `evaluationMap` takes Tot(SheafHom(L,M)⊗K) to SheafHom(SheafHom(K,L),M). Its construction starts from the signed evaluation of homogeneous sections: a section of SheafHom(K,L) acts on the K input and the SheafHom(L,M) factor then acts on the result. Bilinearity and restriction compatibility turn this rule into maps from presheaf tensors in each bidegree. The signed Leibniz rule `evaluationSectionAt_d` makes these maps assemble into a map of total complexes, which factors through sheafification.

The extensionality lemma `tensorTotal_hom_ext` says that a morphism out of a total tensor complex is determined by its values on homogeneous local pure tensors, and `tensorTotalMap_tensorTotalSection` computes `tensorTotalMap f g` on them. The module docstring also announces the value of `evaluationMap` on pure tensors and its functoriality in all three complexes; these results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/EvaluationMorphism.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 32 declarations of the source file 20 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
