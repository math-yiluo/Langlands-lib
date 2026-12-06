# The hypercohomology class of a precomposed Hom comparison

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.EvaluationSquareComparisonClass`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Work on a ringed site whose topology admits sheafification of abelian groups and satisfies `WEqualsLocallyBijective`, with the sheaf tensor product additive in each variable and the tensor bicomplex of any two complexes existing. Let B and P be K-flat and let p:P → SheafHom(B,C) be a map of complexes. Given a derived internal Hom datum, `precomposedHomComparisonClass` represents the composite of Q(p) with the strictly perfect comparison as a degree-zero global hypercohomology class. It uses the cochain map obtained by postcomposing p with the K-injective augmentation of C and transports the class through the model isomorphisms. The theorem `derivedSheafHomGlobalSectionsEquiv_precomposedHomComparisonClass` says that the global Hom comparison `derivedSheafHomGlobalSectionsEquiv` carries it to Q(p) followed by `strictlyPerfectHomComparison X D B C`.

For arbitrary complexes, any morphism σ : Q(SheafHom(B,C)) → RSheafHom(QB,QC) and any class with image Q(p) followed by σ, `derivedCurryHomEquiv_Q_map_comp_of_globalSectionsEquiv` rewrites the currying bijection on that composite as hypercohomology currying followed by the global Hom identification. This identifies the input class for the evaluation-square computation; it does not compute its curried value.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/EvaluationSquareComparisonClass.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
