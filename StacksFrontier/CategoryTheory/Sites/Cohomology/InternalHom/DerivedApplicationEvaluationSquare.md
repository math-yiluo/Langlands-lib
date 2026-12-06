# The derived evaluation square with a K-flat source factor

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedApplicationEvaluationSquare`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a ringed site with sheafification of abelian sheaves, `WEqualsLocallyBijective`, an additive sheaf tensor product and all total tensor complexes, for `f : A ⟶ SheafHom(B, C)` with `B` K-flat, `derivedApplication_curryingSquare` proves `Q f ▷ QB ≫ σ ▷ QB ≫ ε = comparisonRight A B hB ≫ Q(curryHomEquiv f)`: derived evaluation `ε` (`derivedCurryHomEquiv` at the identity) applied after the class of `f` and a morphism `σ : Q(SheafHom(B, C)) ⟶ RSheafHom(QB, QC)` equals the class of the ordinary transpose after the right K-flat tensor comparison.

The hypothesis `hσ` on `σ` is that its composite with the class of the chosen K-flat resolution of `SheafHom(B, C)` equals the prescribed comparison class under the derived global-section equivalence. The proof uses the source currying square for that comparison class, the source naturality of `derivedCurryHomEquiv`, and its description as tensoring followed by evaluation. The theorem does not assert the required compatibility for an arbitrary `σ`.

The module docstring also announces a K-injective variant and the evaluation square at `f = 𝟙`; they are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedApplicationEvaluationSquare.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.derivedApplication_curryingSquare_kInjective`, `AlgebraicGeometry.RingedSite.derivedApplication_eq_cochainEvaluation`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
