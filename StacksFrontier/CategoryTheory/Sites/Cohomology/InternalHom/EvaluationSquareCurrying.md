# Computing the currying comparison for the evaluation square

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.EvaluationSquareCurrying`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Work on a ringed site whose topology admits sheafification of abelian groups and satisfies `WEqualsLocallyBijective`, with the sheaf tensor product additive in each variable and the tensor bicomplex of any two complexes existing. With B and P K-flat, take p:P → SheafHom(B,C). The theorem `derivedCurryGlobalEquiv_precomposedHomComparisonClass` computes the degree-zero global hypercohomology of the derived currying isomorphism on the explicit comparison class `precomposedHomComparisonClass` of p (for the datum `derivedInternalHomOfBifunctor`). It gives the global Hom preimage of the K-flat tensor comparison `comparisonRight P B hB` of the canonical derived tensor product followed by the image in the derived category of the cochain-level transpose `curryHomEquiv X P B C p`. `derivedCurryGlobalEquiv_derivedGlobalSectionsClassOfHomComp_kInjectiveResolution` is the same statement with the class written out and the K-injectivity of SheafHom(B, R(C)) as a hypothesis, R(C) the K-injective resolution of C. The proof cancels the image of the augmentation C → R(C), invertible in the derived category, so that the computation takes place at the K-injective target; the target naturality of the derived currying isomorphism, `derivedCurryIso_naturality_target`, and of the cochain-level transpose carry it back to C.

The theorem `curryingSquare_of_globalSectionsEquiv_precomposedHomComparisonClass` gives the currying square at P: for a comparison σ such that the global Hom identification carries the comparison class of p to Q(p) followed by σ, the currying bijection carries Q(p) followed by σ to the K-flat tensor comparison followed by the class of the transpose of p. The theorem `curryingSquare_of_globalSectionsEquiv_precomposedHomComparisonClass_source` deduces the same square for every map f:A → SheafHom(B,C) from an arbitrary complex A, provided Q(p) is invertible and the same equality holds for σ; its proof passes through the evaluation square.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/EvaluationSquareCurrying.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 18 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.curryingSquare_of_curryGlobalEquiv`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
