# Finite products of values of presheaves, and exactness under filtered colimits

Module `StacksFrontier.Topology.Sheaves.Cohomology.AbelianFilteredColimits.CechComplexOfAFiniteFamily`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file prepares the comparison of Čech complexes of a finite family with colimits of presheaves. It works in `Stacks.Cohomology.CechColimit`, with a category C and a preadditive category A having products and coproducts indexed by types in universe w.

## Main definitions and results

For a family V : T → C with T : Type w:

- `piEval T V` is the functor on presheaves P : Cᵒᵖ ⥤ A sending P to ∏ₜ P(V t), and `sigmaEval T V` sends P to the colimit of the discrete diagram t ↦ P(V t), that is ∐ₜ P(V t), written as precomposition with the discrete diagram followed by `colim`.
- `hasBiproduct_of_finite`: in a preadditive category, a finite family that has a product has a biproduct; it is made a local instance.
- For T finite, `biprodEval T V` sends P to the biproduct ⨁ₜ P(V t). `biprodEvalIsoPiEval` and `biprodEvalIsoSigmaEval` identify it naturally with `piEval T V` and `sigmaEval T V`, and `piEvalIsoSigmaEval` composes them: for a finite family the product functor is isomorphic to the coproduct functor. `discreteDiagIso` is the identification of discrete diagrams that the second isomorphism uses.

`exactAt_succ_of_isColimit`: let J be filtered (or empty), with colimits of shape J in `AddCommGrpCat` that the forgetful functor to types preserves, and let c be a colimit cocone over a diagram K of cochain complexes of abelian groups indexed by ℕ. If every K(i) is exact in degree n + 1, so is the colimit. The proof is elementwise: a cocycle of the colimit comes from a cochain y of some K(i), whose differential becomes zero in some K(i′); there y is a cocycle, hence a coboundary, and its primitive maps to the colimit.

## Watch for

The module docstring announces that the Čech complex functor of a finite family preserves colimits of any shape, the isomorphism between the Čech complex of a colimit and the colimit of the Čech complexes, and that positive-degree exactness of Čech complexes passes to filtered colimits of presheaves of abelian groups. None of these is in the file; its section on preservation of colimits is empty. Tag 0A37 is the docstring's reference.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/AbelianFilteredColimits/CechComplexOfAFiniteFamily.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 9 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.CechColimit.cechComplexFunctor_comp_eval`, `Stacks.Cohomology.CechColimit.cechComplexObjColimitIso`, `Stacks.Cohomology.CechColimit.exactAt_cechComplex_of_isColimit`, `Stacks.Cohomology.CechColimit.isZero_homology_cechComplex_of_isColimit`, `Stacks.Cohomology.CechColimit.preservesColimitsOfShape_cechComplexFunctor`, `Stacks.Cohomology.CechColimit.preservesColimitsOfShape_piEval`, `Stacks.Cohomology.CechColimit.preservesColimitsOfShape_sigmaEval`, `Stacks.Cohomology.CechColimit.preservesColimitsOfShape_whiskeringLeft`.
- 4 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
